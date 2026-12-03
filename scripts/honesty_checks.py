#!/usr/bin/env python3
"""Honesty checks for mplus-chain-lean.

Fake-proof logic is vendored from the method that sorry-detect-v0 found
reliable (lake build plus #print axioms against an allowlist; fail on
sorry / admit / a new axiom / native_decide). Reference, not a runtime
dependency:

    https://github.com/HeywoodGeblomi/sorry-detect-v0
    (scripts/run_checkers.py and PREREG.md)

Allowlist (Lean kernel axioms a declaration may depend on):
    propext, Quot.sound, Classical.choice

This package's theorems are all `by decide` or `rfl` and are expected to
depend on no axioms at all. Anything outside the allowlist fails, including
sorryAx, Lean.ofReduceBool, and native_decide axioms.

README rule (deterministic):
    Split README.md into sentences on punctuation (. ! ?) followed by
    whitespace. If a sentence contains a claim word — proves, proved,
    formalizes, or formalized (whole words, case-insensitive) — it must
    name at least one theorem that actually exists in MplusChain.lean or
    PhysicalSigns.lean
    (as `Name` or Name). A claim-word sentence that names no such
    theorem fails. This is intentionally a narrow string check, not a
    semantic one. On formalize-ratio the current README is written to
    pass (it names P_eig, Q_eig, A_eig). On main's old overclaiming
    README this check is expected to FAIL, because the "The file proves..."
    sentence names no existing theorem.

Hash pin:
    FROZEN_v1.sha256 must stay the original 67476f6 file (sha256 of that
    file is hardcoded below) and must contain the original MplusChain.lean
    line starting f069e2ed9771d2ec.... Then `sha256sum -c` FROZEN_v4.sha256
    if that file is present, else FROZEN_v3.sha256, else FROZEN_v2.sha256,
    else FROZEN_v1.sha256.
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Same allowlist as sorry-detect-v0 / the usual Lean kernel axioms.
ALLOWLIST = frozenset({"propext", "Quot.sound", "Classical.choice"})
FORBIDDEN_AXIOM_SUBSTR = ("sorryAx", "Lean.ofReduceBool", "native_decide")

# sha256 of FROZEN_v1.sha256 itself at 67476f6c3f592c1124e06188e0f7162c6ceb510a
FROZEN_V1_FILE_SHA256 = "565623d1201433d4ac8724c78f4e9eafe16c8221c0008d4335ae6b628cac1f71"
MPLUSCHAIN_V1_LINE_PREFIX = "f069e2ed9771d2ec315b659518043d9784fa4f4017569441b6a55e81081704f3  MplusChain.lean"

CLAIM_WORDS = re.compile(r"\b(proves|proved|formalizes|formalized)\b", re.I)
THEOREM_DEF = re.compile(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)
PRINT_AXIOMS = re.compile(r"#print\s+axioms\s+(?:(?:LucasMplus|PhysicalSigns)\.)?([A-Za-z_][A-Za-z0-9_]*)")
AXIOM_NONE = re.compile(r"'([^']+)' does not depend on any axioms")
AXIOM_DEP = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
SENTENCE_SPLIT = re.compile(r"(?<=[.!?])\s+")

# Lean source tokens that must not appear as actual commands.
# `axiom` is the declaration keyword (not the word "axioms" in a comment).
SRC_FORBIDDEN = re.compile(
    r"(?m)^\s*axiom\b|(?<![\w.])(sorry|admit|native_decide)(?![\w.])"
)


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


def ok(msg: str) -> None:
    print(f"OK: {msg}")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-(.|\n)*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    return text


THEOREM_FILES = ("MplusChain.lean", "PhysicalSigns.lean")


def theorems_in_mplus() -> list[str]:
    """Theorem names from MplusChain.lean and, if present, PhysicalSigns.lean."""
    out: list[str] = []
    for fname in THEOREM_FILES:
        p = ROOT / fname
        if p.is_file():
            out.extend(THEOREM_DEF.findall(p.read_text()))
    return out


def printed_in_axioms() -> list[str]:
    text = (ROOT / "Axioms.lean").read_text()
    return PRINT_AXIOMS.findall(text)


def check_sources_for_forbidden() -> None:
    lean_files = sorted(ROOT.rglob("*.lean"))
    lean_files = [p for p in lean_files if ".lake" not in p.parts and ".git" not in p.parts]
    if not lean_files:
        fail("no .lean sources found")
    for p in lean_files:
        body = strip_lean_comments(p.read_text())
        m = SRC_FORBIDDEN.search(body)
        if m:
            fail(f"{p.relative_to(ROOT)} contains forbidden token {m.group(0)!r}")
    ok(f"no axiom/sorry/admit/native_decide in {len(lean_files)} .lean source(s)")


def check_theorem_coverage() -> None:
    thms = theorems_in_mplus()
    printed = printed_in_axioms()
    missing = [t for t in thms if t not in printed]
    extra = [t for t in printed if t not in thms]
    if missing:
        fail(f"theorems in MplusChain.lean missing from Axioms.lean #print list: {missing}")
    if extra:
        fail(f"Axioms.lean #print list names non-theorems or unknown names: {extra}")
    ok(f"all {len(thms)} theorems in MplusChain.lean are in Axioms.lean's #print list")


def check_print_axioms(output: str) -> None:
    nones = AXIOM_NONE.findall(output)
    deps = AXIOM_DEP.findall(output)
    if not nones and not deps:
        fail("could not parse any #print axioms lines from lake env lean Axioms.lean")
    for name in nones:
        ok(f"{name} depends on no axioms")
    for name, inner in deps:
        axioms = [a.strip() for a in inner.split(",") if a.strip()]
        for a in axioms:
            if any(s in a for s in FORBIDDEN_AXIOM_SUBSTR):
                fail(f"{name} depends on forbidden axiom {a}")
            if a not in ALLOWLIST:
                fail(
                    f"{name} depends on {a}, which is outside the allowlist "
                    f"{sorted(ALLOWLIST)}"
                )
        ok(f"{name} depends on allowlisted axioms only: {axioms}")
    expected = set(printed_in_axioms())
    seen = {n.split(".")[-1] for n in nones} | {n.split(".")[-1] for n in [d[0] for d in deps]}
    missing = expected - seen
    if missing:
        fail(f"#print axioms output missing declarations: {sorted(missing)}")


def fake_proof() -> None:
    print(f"Allowlist: {sorted(ALLOWLIST)}")
    check_sources_for_forbidden()
    check_theorem_coverage()
    build = subprocess.run(
        ["lake", "build"],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    sys.stdout.write(build.stdout)
    sys.stderr.write(build.stderr)
    if build.returncode != 0:
        fail(f"lake build exited {build.returncode}")
    ok("lake build")
    pr = subprocess.run(
        ["lake", "env", "lean", "Axioms.lean"],
        cwd=ROOT,
        text=True,
        capture_output=True,
    )
    out = (pr.stdout or "") + (pr.stderr or "")
    sys.stdout.write(pr.stdout or "")
    sys.stderr.write(pr.stderr or "")
    if pr.returncode != 0:
        fail(f"lake env lean Axioms.lean exited {pr.returncode}")
    check_print_axioms(out)
    ok("fake-proof check passed")


def readme_claim_check(readme: Path | None = None) -> None:
    path = readme or (ROOT / "README.md")
    text = path.read_text()
    thms = theorems_in_mplus()
    if not thms:
        fail("no theorems found in MplusChain.lean")
    # Collapse newlines to spaces so a wrapped sentence is one unit.
    flat = " ".join(text.split())
    sentences = [s.strip() for s in SENTENCE_SPLIT.split(flat) if s.strip()]
    failed = []
    checked = 0
    for s in sentences:
        if not CLAIM_WORDS.search(s):
            continue
        checked += 1
        named = [t for t in thms if re.search(rf"(?:`{re.escape(t)}`|\b{re.escape(t)}\b)", s)]
        if not named:
            failed.append(s)
            print(f"FAIL sentence (claim word, no existing theorem named): {s}")
        else:
            ok(f"claim sentence names {named}")
    if checked == 0:
        # No claim-word sentences is fine; nothing overclaimed in this file.
        ok(f"{path.name}: no claim-word sentences")
        return
    if failed:
        fail(
            f"{path.name}: {len(failed)} claim-word sentence(s) name no theorem "
            f"from MplusChain.lean"
        )
    ok(f"{path.name}: {checked} claim-word sentence(s) each name a real theorem")


def hash_pin() -> None:
    v1 = ROOT / "FROZEN_v1.sha256"
    if not v1.is_file():
        fail("FROZEN_v1.sha256 is missing")
    got = sha256_file(v1)
    if got != FROZEN_V1_FILE_SHA256:
        fail(
            f"FROZEN_v1.sha256 itself has sha256 {got}, expected "
            f"{FROZEN_V1_FILE_SHA256} (the original file from 67476f6)"
        )
    ok("FROZEN_v1.sha256 file hash matches the 67476f6 pin")
    body = v1.read_text()
    if MPLUSCHAIN_V1_LINE_PREFIX not in body.splitlines() and MPLUSCHAIN_V1_LINE_PREFIX not in body:
        fail(
            "FROZEN_v1.sha256 does not contain the original MplusChain.lean line "
            f"starting {MPLUSCHAIN_V1_LINE_PREFIX[:16]}..."
        )
    # tolerate missing trailing-newline issues by also checking startswith on a line
    if not any(line.startswith("f069e2ed9771d2ec") and "MplusChain.lean" in line for line in body.splitlines()):
        fail("FROZEN_v1.sha256 has no MplusChain.lean line starting f069e2ed9771d2ec")
    ok("FROZEN_v1.sha256 contains the original MplusChain.lean hash line")
    for label in ("FROZEN_v4.sha256", "FROZEN_v3.sha256", "FROZEN_v2.sha256", "FROZEN_v1.sha256"):
        pin = ROOT / label
        if pin.is_file():
            rec = subprocess.run(["sha256sum", "-c", label], cwd=ROOT, text=True, capture_output=True)
            sys.stdout.write(rec.stdout)
            sys.stderr.write(rec.stderr)
            if rec.returncode != 0:
                fail(f"sha256sum -c {label} failed")
            ok(f"verified {label} against the current tree")
            break
    else:
        fail("no FROZEN_v4.sha256, FROZEN_v3.sha256, FROZEN_v2.sha256, or FROZEN_v1.sha256 to verify")


def main(argv: list[str]) -> None:
    if len(argv) < 2 or argv[1] in {"-h", "--help", "all"}:
        cmds = argv[1:] if argv[1:] == ["all"] else []
        if cmds == ["all"] or (len(argv) > 1 and argv[1] == "all"):
            fake_proof()
            readme_claim_check()
            hash_pin()
            ok("all honesty checks passed")
            return
        if len(argv) < 2 or argv[1] in {"-h", "--help"}:
            print("usage: honesty_checks.py [fake-proof|readme|hashes|all]")
            raise SystemExit(2)
    cmd = argv[1]
    if cmd == "fake-proof":
        fake_proof()
    elif cmd == "readme":
        path = Path(argv[2]) if len(argv) > 2 else None
        readme_claim_check(path)
    elif cmd == "hashes":
        hash_pin()
    else:
        print("usage: honesty_checks.py [fake-proof|readme|hashes|all]", file=sys.stderr)
        raise SystemExit(2)


if __name__ == "__main__":
    main(sys.argv)
