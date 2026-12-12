#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Convert Lean sources to public modules, and render module-form generator output."""

import argparse
from functools import partial
from pathlib import Path
import re


# Lean import commands in the source tree each occupy one line.
IMPORT = re.compile(r"(?:(?:public|meta) +)*import\b[^\n]*")
MODULE = re.compile(r"module\b")
BLOCK_DELIMITER = re.compile(r"/-|-/")
SECTION = "@[expose] public section\n"
PRIVATE_HELPER = re.compile(
    r"^private ((?:(?:noncomputable|partial|meta) )?(?:theorem|def|abbrev|structure|inductive|opaque) )"
    r"([^\s(:{]+)", re.MULTILINE,
)
META_INITIALIZE = re.compile(r"^(?P<indent>[ \t]*)initialize\b", re.MULTILINE)


def skip_trivia(source, start, *, include_module_docs=False):
    """Skip whitespace and comments, including nested Lean block comments."""
    pos = start
    while pos < len(source):
        if source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            newline = source.find("\n", pos)
            pos = len(source) if newline < 0 else newline + 1
        elif source.startswith("/-", pos):
            if source.startswith("/--", pos):
                break
            if not include_module_docs and source.startswith("/-!", pos):
                break
            depth = 1
            pos += 2
            while depth:
                delimiter = BLOCK_DELIMITER.search(source, pos)
                if delimiter is None:
                    raise ValueError("unterminated Lean block comment")
                depth += 1 if delimiter.group() == "/-" else -1
                pos = delimiter.end()
        else:
            break
    return pos


def scope_helpers(source, scope, names):
    """Give shared generator helpers distinct names while preserving local use."""
    command = re.compile(r"^(?=\S)(?!\||where\b|termination_by\b|decreasing_by\b)", re.MULTILINE)
    for name in names:
        declaration = re.search(
            rf"^(?:(?:protected|noncomputable|partial|meta) )*"
            rf"(?:def|abbrev|theorem|opaque) (?P<name>{re.escape(name)})(?=[\s(:{{])",
            source, re.MULTILINE,
        )
        if declaration is None:
            continue
        following = command.search(source, declaration.end())
        boundary = following.start() if following else len(source)
        source = source[:boundary] + f"open {scope} ({name})\n\n" + source[boundary:]
        position = declaration.start("name")
        source = source[:position] + scope + "." + source[position:]
    return source


def module_source(source, *, meta_initializers=False, public_helpers=(),
                  helper_scope=None, scoped_helpers=()):
    """Expose legacy declarations and selected helpers used in public terms."""
    if public_helpers:
        source = PRIVATE_HELPER.sub(
            lambda match: match[1] + match[2] if match[2] in public_helpers else match[0], source
        )
    if scoped_helpers:
        if helper_scope is None:
            raise ValueError("scoped helpers require a Lean namespace")
        source = scope_helpers(source, helper_scope, scoped_helpers)
    start = skip_trivia(source, 0)
    if MODULE.match(source, start):
        return source

    header = [source[:start]]
    if start and source[start - 1] != "\n":
        header.append("\n")
    header.append("module\n")
    pos = start
    if re.match(r"prelude\b", source[pos:]):
        header.append("prelude\n")
        pos += len("prelude")
    while True:
        token = skip_trivia(source, pos, include_module_docs=True)
        match = IMPORT.match(source, token)
        if match is None:
            break
        header.append(source[pos:token])
        line = match.group()
        if not line.startswith("public "):
            header.append("public ")
        header.append(line)
        pos = match.end()
    if header[-1] and not header[-1].endswith("\n"):
        header.append("\n")
    body = source[pos:].lstrip("\r\n")
    if meta_initializers:
        body = META_INITIALIZE.sub(r"\g<indent>meta initialize", body)
    return "".join(header) + "\n" + SECTION + "\n" + body


def module_renderer(*public_helpers, helper_scope=None, scoped_helpers=()):
    return partial(module_source, public_helpers=public_helpers,
                   helper_scope=helper_scope, scoped_helpers=scoped_helpers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if any input needs conversion")
    parser.add_argument("--meta-initializers", action="append", default=[], type=Path,
                        metavar="FILE", help="convert initialize commands in this legacy file")
    parser.add_argument("sources", nargs="+", type=Path, help="Lean files or source directories")
    args = parser.parse_args()
    sources = set()
    for path in args.sources:
        sources.update(path.rglob("*.lean") if path.is_dir() else [path])
    meta = {path.resolve() for path in args.meta_initializers}
    if missing := meta - {path.resolve() for path in sources}:
        parser.error(f"no matching Lean source for: {', '.join(map(str, sorted(missing)))}")
    changed = []
    for path in sorted(sources):
        original = path.read_bytes().decode("utf-8")
        converted = module_source(original, meta_initializers=path.resolve() in meta)
        if converted != original:
            changed.append(path)
            if not args.check:
                path.write_bytes(converted.encode("utf-8"))
    if args.check and changed:
        parser.exit(1, "\n".join(map(str, changed)) + "\n")
    print(f"{len(sources)} Lean sources scanned, {len(changed)} converted")


if __name__ == "__main__":
    main()
