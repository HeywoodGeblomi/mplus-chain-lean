#!/usr/bin/env python3
"""Build and honesty checks for every Lean module in this repository.

Usage: python3 scripts/honesty.py [static|build|lean|all]
"""
from __future__ import annotations

import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Original FROZEN_v1.sha256 from commit 67476f6. Never rewrite historical hashes.
FROZEN_V1_SHA256 = "565623d1201433d4ac8724c78f4e9eafe16c8221c0008d4335ae6b628cac1f71"
SKIP = {".git", ".lake", "__pycache__"}
errors: list[str] = []


def fail(message: str) -> None:
    errors.append(message)
    print("FAIL:", message, file=sys.stderr)


def files(pattern: str) -> list[Path]:
    return sorted(
        p for p in ROOT.rglob(pattern)
        if p.is_file() and not (set(p.relative_to(ROOT).parts) & SKIP)
    )


def rel(p: Path) -> str:
    return p.relative_to(ROOT).as_posix()


def module_name(p: Path) -> str:
    return ".".join(p.relative_to(ROOT).with_suffix("").parts)


def strip_comments(src: str) -> str:
    """Remove nested comments and string/character literals, preserving newlines."""
    out: list[str] = []
    i, depth, n = 0, 0, len(src)

    def blank(s: str) -> None:
        out.append("".join("\n" if c == "\n" else " " for c in s))

    while i < n:
        if src.startswith("/-", i):
            depth += 1
            blank("/-")
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            blank("-/")
            i += 2
        elif depth:
            blank(src[i])
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            blank(src[i:j])
            i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(n, j + 1)
            blank(src[i:j])
            i = j
        else:
            if src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
                m = re.match(r"'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'", src[i:i + 10])
                if m:
                    blank(m.group(0))
                    i += len(m.group(0))
                    continue
            out.append(src[i])
            i += 1
    return "".join(out)


IDENT = r"(?:[^\W\d][\w'!?]*|«[^»]+»)"
NAME = rf"{IDENT}(?:\.{IDENT})*"
DECL = re.compile(
    rf"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
    rf"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|scoped|local)[ \t]+)*"
    rf"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\b"
    rf"(?:[ \t]+({NAME}))?"
)
SCOPE = re.compile(rf"(?m)^[ \t]*(namespace|section|mutual|end)\b(?:[ \t]+({NAME}))?")
FORBIDDEN = re.compile(
    r"(?<![\w'])(?:sorry|sorryAx|admit|axiom|native_decide|opaque|unsafe|"
    r"implemented_by|extern|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC)(?![\w'])"
)
BANNED_OVERCLAIMS = [
    r"\b(?:we|this (?:repo|repository|package))\s+(?:have\s+)?(?:proved|proves|solved)\s+P\s*=\s*(?:NP|BQP)\b",
    r"\bunconditionally proves (?:all|every) (?:geometric|physical)\b",
    r"\b(?:completely|fully) formalized (?:geometry|physical theory|Masur.Veech)\b",
    r"\bformal refutation\s+`no_universal_two_to_one`\s*\(every\s+`M_D`",
    r"\bThe file proves, in this encoding: one block of\b",
    r"\bWith physical signs the trace ratio is about 1\.40\b",
]


def declarations(p: Path) -> list[tuple[str, str, int]]:
    code = strip_comments(p.read_text(encoding="utf-8"))
    events = [(m.start(), "scope", m) for m in SCOPE.finditer(code)]
    events += [(m.start(), "decl", m) for m in DECL.finditer(code)]
    stack: list[tuple[str, str]] = []
    result = []
    for pos, typ, m in sorted(events, key=lambda e: e[0]):
        if typ == "scope":
            kind, name = m.group(1), m.group(2) or ""
            if kind == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((kind, name))
        else:
            kind, name = m.group(1), m.group(2)
            if not name:
                continue  # anonymous instance
            ns = [n for k, n in stack if k == "namespace"]
            full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
            result.append((full, kind, code.count("\n", 0, pos) + 1))
    return result


def check_sources() -> None:
    lean = files("*.lean")
    if not lean:
        fail("no Lean files found")
    for p in lean:
        code = strip_comments(p.read_text(encoding="utf-8"))
        for m in FORBIDDEN.finditer(code):
            line = code.count("\n", 0, m.start()) + 1
            fail(f"{rel(p)}:{line}: forbidden Lean construct {m.group(0)!r}")
    print(f"Source check: {len(lean)} Lean files scanned")


def check_hashes() -> None:
    v1 = ROOT / "FROZEN_v1.sha256"
    if not v1.is_file():
        fail("FROZEN_v1.sha256 is missing")
    elif hashlib.sha256(v1.read_bytes()).hexdigest() != FROZEN_V1_SHA256:
        fail("FROZEN_v1.sha256 differs from the original frozen manifest")
    for manifest in files("FROZEN_*.sha256"):
        count = 0
        for no, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip():
                continue
            m = re.fullmatch(r"([0-9a-fA-F]{64}) [ *](.+)", line)
            if not m:
                fail(f"{rel(manifest)}:{no}: malformed hash entry")
                continue
            expected, name = m.groups()
            target = (manifest.parent / name).resolve()
            if not target.is_relative_to(ROOT.resolve()):
                fail(f"{rel(manifest)}:{no}: path outside repository: {name}")
            elif not target.is_file():
                fail(f"{rel(manifest)}:{no}: missing file {name}")
            elif hashlib.sha256(target.read_bytes()).hexdigest() != expected.lower():
                fail(f"{rel(manifest)}:{no}: hash mismatch for {name}")
            count += 1
        if count == 0:
            fail(f"{rel(manifest)}: empty manifest")
        print(f"Hash check: {rel(manifest)} ({count} entries)")


def section(text: str, label: str) -> str:
    start, end = f"<!-- {label}:start -->", f"<!-- {label}:end -->"
    if text.count(start) != 1 or text.count(end) != 1:
        fail(f"CLAIMS.md must contain exactly one marked {label}")
        return ""
    return text.split(start, 1)[1].split(end, 1)[0]


def claim_rows() -> list[tuple[str, str, list[str], str]]:
    path = ROOT / "CLAIMS.md"
    if not path.is_file():
        fail("CLAIMS.md is missing")
        return []
    rows = []
    ids = set()
    for line in section(path.read_text(encoding="utf-8"), "claim-table").splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if cells == ["ID", "Claim or artifact", "Module", "Lean declarations", "Status"]:
            continue
        if all(re.fullmatch(r":?-+:?", c) for c in cells):
            continue
        if len(cells) != 5:
            fail(f"malformed claim row: {line}")
            continue
        cid, claim, mod, decls, status = cells
        if cid in ids:
            fail(f"duplicate claim ID {cid}")
        ids.add(cid)
        if not claim:
            fail(f"{cid}: empty claim")
        if not re.fullmatch(r"(?:Proved|Definition|Algebraic certificate|Artifact|Not proved in Lean)(?: — .+)?", status):
            fail(f"{cid}: invalid status {status!r}")
        modules = re.findall(r"`([^`]+)`", mod)
        names = re.findall(r"`([^`]+)`", decls)
        if status.startswith(("Not proved in Lean", "Artifact")):
            if names or modules:
                fail(f"{cid}: unproved or artifact row must not cite Lean declarations")
            rows.append((cid, "", [], status))
        else:
            if len(modules) != 1 or not names:
                fail(f"{cid}: expected one module and at least one declaration")
            module = modules[0] if modules else ""
            for name in names:
                rows.append((cid, module, [name], status))
    if not rows:
        fail("claim table is empty")
    return rows


def inventory_rows() -> list[tuple[str, str]]:
    path = ROOT / "CLAIMS.md"
    if not path.is_file():
        return []
    result = []
    module = None
    for line in section(path.read_text(encoding="utf-8"), "declaration-inventory").splitlines():
        h = re.fullmatch(r"### `([^`]+)`", line)
        if h:
            module = h.group(1)
        elif line.startswith("- "):
            if module is None:
                fail("inventory entry without a module")
            else:
                result.extend((module, n) for n in re.findall(r"`([^`]+)`", line))
    return result


def repository_files() -> list[str]:
    p = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                       cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    return sorted({f for f in p.stdout.split("\0") if f and (ROOT / f).is_file() and not (set(Path(f).parts) & SKIP)})


def check_docs() -> None:
    lean = {module_name(p): p for p in files("*.lean")}
    source = {m: {n: k for n, k, _ in declarations(p)} for m, p in lean.items()}
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    if not re.search(r"\[[^\]]+\]\(CLAIMS\.md(?:#[^)]*)?\)", readme):
        fail("README.md must link to CLAIMS.md")
    lean_files = {rel(p) for p in lean.values()}
    rows = claim_rows()
    for cid, mod, names, status in rows:
        for name in names:
            if mod not in source:
                fail(f"{cid}: unknown module {mod}")
            elif name not in source[mod]:
                fail(f"{cid}: {name} is not declared in {mod}.lean")
            elif status.startswith(("Proved", "Algebraic certificate")) and source[mod][name] not in {"theorem", "lemma"}:
                fail(f"{cid}: {name} is not a theorem")
    inventory = inventory_rows()
    expected = {(m, n) for m, ds in source.items() for n in ds}
    actual = set(inventory)
    if len(actual) != len(inventory):
        fail("duplicate entries in declaration inventory")
    for m, n in sorted(expected - actual):
        fail(f"declaration missing from inventory: {m}: {n}")
    for m, n in sorted(actual - expected):
        fail(f"inventory cites nonexistent declaration: {m}: {n}")

    claims = (ROOT / "CLAIMS.md").read_text(encoding="utf-8") if (ROOT / "CLAIMS.md").is_file() else ""
    for p in repository_files():
        if f"`{p}`" not in claims:
            fail(f"repository artifact not listed in CLAIMS.md: {p}")

    namespaces = set()
    for p in lean.values():
        for m in re.finditer(rf"(?m)^[ \t]*namespace[ \t]+({NAME})", strip_comments(p.read_text(encoding="utf-8"))):
            namespaces.add(m.group(1).split(".")[0])
    all_names = {n for ds in source.values() for n in ds}
    all_short = {n.split(".")[-1] for n in all_names}
    for doc in [ROOT / "README.md", ROOT / "CLAIMS.md"]:
        if not doc.is_file():
            continue
        text = doc.read_text(encoding="utf-8")
        flat = " ".join(text.split())
        for pattern in BANNED_OVERCLAIMS:
            if re.search(pattern, flat, re.I):
                fail(f"{rel(doc)}: banned overclaim matching {pattern!r}")
        for token in re.findall(r"`([^`\n]+)`", text):
            if token in lean_files:
                continue
            if re.fullmatch(NAME, token) and "." in token and token.split(".")[0] in namespaces:
                if token not in all_names and not any(n.startswith(token + ".") for n in all_names):
                    fail(f"{rel(doc)}: unknown qualified declaration {token}")
            if doc.name == "README.md" and re.fullmatch(r"[a-z][A-Za-z0-9]*(?:_[A-Za-z0-9]+)+", token):
                if token not in all_short:
                    fail(f"README.md: unknown declaration {token}")
    print(f"Documentation check: {len({r[0] for r in rows})} claim rows, {len(actual)} inventoried declarations")


def imports(p: Path) -> list[str]:
    code = strip_comments(p.read_text(encoding="utf-8"))
    result = []
    for line in code.splitlines():
        m = re.match(r"\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
        if m:
            result.extend(m.group(1).split())
    return result


def ordered_modules() -> list[str]:
    mods = {module_name(p): p for p in files("*.lean")}
    order: list[str] = []
    state: dict[str, int] = {}

    def visit(m: str) -> None:
        if state.get(m) == 2:
            return
        if state.get(m) == 1:
            raise RuntimeError(f"import cycle at {m}")
        state[m] = 1
        for dep in imports(mods[m]):
            if dep in mods:
                visit(dep)
        state[m] = 2
        order.append(m)

    for m in mods:
        visit(m)
    return order


def run(cmd: list[str], capture: bool = False) -> str:
    print("+", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=ROOT, text=True,
                       stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.STDOUT if capture else None)
    if p.returncode:
        if capture and p.stdout:
            print(p.stdout, file=sys.stderr)
        raise RuntimeError(f"command failed with exit code {p.returncode}: {' '.join(cmd)}")
    return p.stdout or ""


def build() -> None:
    run(["lake", "build"])
    for m in ordered_modules():
        p = ROOT.joinpath(*m.split(".")).with_suffix(".lean")
        out = ROOT / ".lake" / "build" / "lib" / "lean"
        target = out.joinpath(*m.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        run(["lake", "env", "lean", "-DwarningAsError=true", "-o", str(target), rel(p)])
    print(f"Build check: {len(files('*.lean'))} Lean files compiled")


def lean_audit() -> None:
    mods = ordered_modules()
    rows = claim_rows()
    cited = {(m, n) for _, m, ns, _ in rows for n in ns}
    cited_all = sorted(cited | set(inventory_rows()))

    def q(s: str) -> str:
        return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'

    lines = ["import Lean"] + [f"import {m}" for m in mods]
    lines += [
        "",
        "open Lean Elab Command",
        "",
        "run_cmd do",
        "  let env ← getEnv",
        "  let mods : Array String := #[" + ", ".join(q(m) for m in mods) + "]",
        "  let mut count : Nat := 0",
        "  for idx in [:env.header.moduleNames.size] do",
        "    let modName := env.header.moduleNames[idx]!",
        "    if mods.contains modName.toString then",
        "      for name in env.header.moduleData[idx]!.constNames do",
        "        let axs ← liftCoreM <| collectAxioms name",
        "        count := count + 1",
        "        let userName := privateToUserName name",
        "        let kind := match env.find? name with",
        "          | some (.thmInfo _) => \"theorem\"",
        "          | some (.axiomInfo _) => \"axiom\"",
        "          | _ => \"other\"",
        "        logInfo m!\"AUDIT|{modName}|{userName}|{kind}|{String.intercalate \",\" (axs.toList.map Name.toString)}\"",
        "  logInfo m!\"AUDIT_COUNT|{count}\"",
    ]
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="honesty-", dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "HonestyAudit.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        output = run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], capture=True)
    compiled: dict[tuple[str, str], str] = {}
    count = 0
    reported = None
    theorems = 0
    used: set[str] = set()
    for line in output.splitlines():
        if "AUDIT|" in line:
            parts = line.split("AUDIT|", 1)[1].split("|")
            if len(parts) != 4:
                fail(f"unparseable audit line: {line}")
                continue
            mod, name, kind, axs = parts
            count += 1
            theorems += kind == "theorem"
            compiled[(mod, name)] = kind
            axioms = {a.strip() for a in axs.split(",") if a.strip()}
            used.update(axioms)
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                fail(f"{mod}: {name} depends on nonstandard axioms: {sorted(bad)}")
        elif "AUDIT_COUNT|" in line:
            reported = int(line.split("AUDIT_COUNT|", 1)[1])
    if count == 0 or reported != count:
        fail(f"incomplete axiom audit: parsed {count}, reported {reported}")
    for mod, name in cited_all:
        if (mod, name) not in compiled:
            fail(f"compiled module {mod} does not contain {name}")
    for cid, mod, names, status in rows:
        for name in names:
            if status.startswith(("Proved", "Algebraic certificate")) and compiled.get((mod, name)) != "theorem":
                fail(f"{cid}: compiled declaration {mod}: {name} is not a theorem")
    print(f"Axiom check: {count} compiled declarations ({theorems} theorems) in {len(mods)} modules")
    print(f"Axioms used: {', '.join(sorted(used)) or 'none'}")
    print(f"Compiled documentation references: {len(cited_all)} checked")


def main() -> int:
    os.chdir(ROOT)
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode not in {"static", "build", "lean", "all"}:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        if mode in {"static", "all"}:
            check_sources()
            check_hashes()
            check_docs()
        if mode in {"build", "all"} and not errors:
            build()
        if mode in {"lean", "all"} and not errors:
            lean_audit()
    except (RuntimeError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        fail(str(exc))
    if errors:
        print(f"Honesty checks: FAIL ({len(errors)} error(s))", file=sys.stderr)
        return 1
    print(f"Honesty checks ({mode}): OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
