# Comment- and string-aware scanner over Lean sources, shared by scripts/check-no-sorry.sh
# (mode=sorry), scripts/check-no-custom-axiom.sh (mode=axiom),
# scripts/check-root-aggregator.sh (mode=root, mode=import-lines) and the Comparator import
# boundary (mode=import, mode=imports; scripts/check-comparator.sh). Invoke as
#     awk -v mode=sorry -f scripts/lean-code-scan.awk FILE...
# and it prints `file:line:content` for every violating line; no output means clean.
#
# mode=comparator-code prints comment- and string-free code lines with file/line locations for
# the Comparator reference-hole validator. `sorryAx` remains visible, including its escaped name.
# mode=import (needs `-v import_target=<Name>`) prints one `file: forbidden import of
# <Name>` line per file whose import list names a module equal to `<Name>` or dotted under
# it (`<Name>.Sub`), honouring `module`/`public`/`meta`/`all` import modifiers. mode=imports
# instead prints every direct imported module name, one per line, for project-local
# dependency checks (transitive bridge detection). mode=import-lines prints
# `file:line:module` for every import of the module header, with the line of its `import`
# keyword: it reads tokens only up to the first one that cannot belong to the header (optional
# `module` and `prelude`, then `[public|private] [meta] import [all] <module>` items), so an
# `import` inside a command body is never reported, and takes each line number from the same
# tokens it recognises imports in. mode=body prints what is left of a file without its comments
# and header imports: the text of every non-blank line, literals included, with each comment
# replaced by a space (scripts/check-pin-types.sh compares two versions of a file by it). A line
# holding both an import and a later command is printed whole. mode=import and mode=imports may be invoked on multiple files;
# state resets per file, and the accumulated per-file import list is only resolved once the
# whole file has been scanned (at the next file's FNR==1, or at END for the last file), so a
# block comment that falls between `import` and the module name on separate tokens is
# rejoined the same way the rest of this scanner already treats comments: as a token
# separator, not as hidden text. Unlike every other mode, import modes keep each
# `«…»` escape's literal text in the code stream instead of collapsing it to the opaque `«x»`
# token the other modes use (below), and then unescape it per dotted component
# (`normalizeEscapedModule`) before comparing against a plain module name: `import
# «ComparatorChallenge»` and `import TDA.«Probability».SamplingCoverage` are recognised the
# same as their unescaped spelling, matching Lean's own treatment of `«…»` as mere syntax for
# writing an identifier, not a different name.
#
# Lexing rules (state is reset per file):
#   * block comments `/- … -/` nest and may span lines, and leave a space in the code stream (they
#     separate tokens: `import A/- -/open B` is two commands); line comments `-- …` run to end of line;
#   * string literals `"…"` (with `\"` escapes, spanning lines — Lean allows raw newlines in
#     strings) are opaque: their content is replaced by `""` in the code stream, so a `/-`,
#     `--`, `sorry` or `axiom` inside a string neither opens a comment nor trips a rule;
#   * interpolation holes are code, including nested comments and literals. In hole-detecting
#     modes (sorry, stable, comparator-code), a known same-line prefix (including throwError)
#     or a same-line suffix matching [A-Za-z0-9_]! plus optional whitespace outside a hole
#     selects streaming interpolation, and other non-raw strings try brace candidates within
#     their ordinary quote boundaries.
#     For an unknown prefix outside a hole, a leading '}' character on the hole's opening
#     line closes an ambiguous hole before an ordinary closing quote or a comment that
#     would consume that quote on the same line.
#     A candidate is read as code, so an escaped quote encountered as code starts a nested
#     literal and hides the rest of the candidate. Only balanced candidates contribute hole words.
#     The ordinary reading supplies surrounding code and trailing staging markers.
#     An escaped opening brace \{ is literal. Other modes retain the prefix-based scan.
#   * raw string literals `r"…"`, `r#"…"#`, `r##"…"##` … are opaque: no escapes, closed only
#     by `"` followed by the same number of `#`; recognised where the `r` cannot be part of
#     an identifier;
#   * escaped identifiers `«…»` are opaque (a `--`, `/-`, `"` or `sorry` inside is part of the
#     name) and appear in the code stream as `«x»`, except `«sorryAx»`, which is the name of the
#     axiom behind `sorry` and appears as `sorryAx`; length() and substr() agree on `«` whether
#     the awk counts bytes or characters;
#   * character literals `'x'` / `'\n'` are opaque, recognised only where a `'` cannot be part
#     of an identifier (`h'` stays an identifier).
# mode=sorry and mode=stable flag a code line containing the token `sorry`, `admit` or `sorryAx`
# (a direct use of the axiom behind `sorry`, also written `«sorryAx»`).
# mode=axiom and mode=stable_axiom flag a code line containing the keyword `axiom`, `opaque` or
# `unsafe` anywhere: Lean reserves these words, so outside comments, strings and `«…»` escapes
# (and after a `.`, where they are a name component) they are keywords, whatever command prefix
# (`set_option … in`, `open … in`) or modifier (`public`, `private`, attributes) comes first.
# `constant` declares nothing in Lean 4 (no such command) and stays flagged only at the start of a
# line, behind attributes and modifiers, as before. A keyword may end its line (`axiom` ⏎
# `bad : False`), and is flagged there.
# mode=root flags every line whose code is neither blank, the `module` header nor an `import` of
# exactly ONE module name (optionally `public`/`private`/`meta`-prefixed): the root aggregator
# carries imports and comments only. It honours no marker. One name per line means no command can
# follow an import on the same line (`import A open B`, `import A declare_syntax_cat s`) without a
# keyword list. A module name is dotted components; `«…»` escapes and non-ASCII characters are
# accepted, ASCII punctuation other than `_ ' ! ?` is not (matched by an explicit character list,
# never a byte range, so mawk, nawk and gawk in any locale agree).
# The ALLOW_ markers are honoured ONLY in the trailing line comment of the violating line
# (`… := sorry -- ALLOW_SORRY: #12 reason`), never inside a string or a block comment.
BEGIN { q = "\047"; G = "«"; GC = "»"; LG = length(G); LGC = length(GC); SENTINEL = sprintf("%c", 1)
  # Byte mode (LG > 1): seqlen maps UTF-8 lead bytes to sequence lengths; character mode leaves it empty (substr() reads a whole character).
  if (LG > 1) {
    for (b = 192; b < 224; b++) seqlen[sprintf("%c", b)] = 2
    for (b = 224; b < 240; b++) seqlen[sprintf("%c", b)] = 3
    for (b = 240; b < 248; b++) seqlen[sprintf("%c", b)] = 4
    for (b = 128; b < 256; b++) ord[sprintf("%c", b)] = b
  }
  holeMode = mode == "sorry" || mode == "stable" || mode == "comparator-code"
  if (mode == "import" && import_target == "") {
    print "lean-code-scan.awk: mode=import requires import_target" > "/dev/stderr"; exit 2
  }
}
FNR == 1 {
  if (holeMode) scanSourceFile()
  checkNestedInterpolation()
  if (mode == "import-lines" && hstate == 3) emitHeaderImport()
  if (mode == "import-lines" || mode == "body") { hstate = 0; hdone = 0; import_file = FILENAME }
  if ((mode == "import" || mode == "imports") && import_file != "") {
    if (mode == "import") {
      if (moduleHasImport(import_code, import_target))
        printf "%s: forbidden import of %s\n", import_file, import_target
    } else {
      emitImports(import_code)
    }
  }
  if (mode == "import" || mode == "imports") { import_file = FILENAME; import_code = "" }
  depth = 0; inStr = 0; rawHashes = -1; interp = 0; hole = 0; holeStr = 0; holeCmt = 0
  interpDepth = 0; plainHoles = 0; nestedFile = ""
}
mode == "import-lines" && hdone { next }
holeMode { sourceLines[++sourceCount] = $0; sourceFile = FILENAME; next }
{ scanLine($0, FILENAME, FNR) }

# Keep one file available for lookahead, since a brace region within a string can span lines.
function scanSourceFile(   k) {
  for (k = 1; k <= sourceCount; k++) {
    scanLine(sourceLines[k], sourceFile, k)
    delete sourceLines[k]; delete inferredWords[k]
  }
  sourceCount = 0
}
function scanLine(input, file, lineNumber,   ln, unknownHoleStart) {
  line = input; code = ""; inLine = 0; trailing = ""
  n = length(line); i = 1; text = ""; joined = 0; last = 1; skipping = 0
  probeStart = 0
  while (i <= n || probeStart) {
    if (i > n) {
      if (!probeAtQuote && probeLine < sourceCount) {
        probeWords[probeLine] = holeWords(code)
        setProbeLine(sourceLines[++probeLine], 1)
        code = ""; inLine = 0; i = 1
      } else restoreString(input)
      continue
    }
    c = substr(line, i, 1); two = substr(line, i, 2)
    if (mode == "body") {                          # copy what the previous step consumed
      if (skipping) joinAtComment()
      else copyText(substr(line, last, i - last))
      last = i
      if (inStr) skipping = hole > 0 && (holeCmt > 0 || inLine || (!holeStr && (two == "/-" || two == "--")))
      else skipping = depth > 0 || inLine || two == "/-" || two == "--"
    }
    if (rawHashes >= 0) {                          # raw string: `"` + rawHashes × `#` closes it
      if (c == "\"" && substr(line, i + 1, rawHashes) == hashes(rawHashes)) {
        i += 1 + rawHashes; rawHashes = -1; code = code "\"\""
        if (holeStr) holeStr = 0; else inStr = 0
      } else i++
      continue
    }
    if (inStr && hole > 0) {                       # inside an interpolation hole: Lean code
      if (holeCmt > 0) {                            # block comment inside the hole
        if (two == "-/") { holeCmt--; i += 2; continue }
        if (two == "/-") { holeCmt++; i += 2; continue }
        i++; continue
      }
      if (inLine) { i++; continue }                # `--` inside a hole: rest of line is comment
      if (holeStr) { if (c == "\\") { i += 2; continue } if (c == "\"") holeStr = 0; i++; continue }
      if (substr(line, i, LG) == G) { j = skipGuillemets(line, i); code = code opaqueEscape(line, i, j); i = j; continue }
      if (two == "/-") { holeCmt = 1; if (!plainHoles) code = code " "; i += 2; continue }
      if (two == "--") { inLine = 1; trailing = substr(line, i); i += 2; continue }
      if (c == "\"") {
        knownPrefix = interpolationStart(code, 1)
        if (!plainHoles && (holeMode || knownPrefix)) {
          outerHole[++interpDepth] = hole
          outerInterp[interpDepth] = interp
          hole = 0; interp = !holeMode || knownPrefix
          nestedFile = file
        } else holeStr = 1
        code = code "\"\""; i++; continue
      }
      if (c == "r" && !plainHoles && (j = rawLiteralQuote(line, i, code)) > i) {
        holeStr = 1; rawHashes = j - i - 1; i = j + 1; continue
      }
      if (c == q && !plainHoles && (j = charLiteralEnd(line, i, code)) > i) {
        # An unknown top-level prefix can take an ordinary string argument. Keep its
        # quote boundary if the old scan closed the hole at a brace character.
        if (interp == 2 && hole == 1 && unknownHoleStart &&
            substr(line, unknownHoleStart + 1, i - unknownHoleStart - 1) ~ /^[[:space:]]*$/ &&
            substr(line, i + 1, 1) == "}" && endsAtOrdinaryQuote(line, j)) hole = 0
        code = code "''"; i = j; continue
      }
      if (c == "{") hole++
      if (c == "}") {
        hole--
        if (hole == 0) {
          if (probeStart && interpDepth == probeDepth) {
            probeWords[probeLine] = holeWords(code)
            for (ln in probeWords) {
              if (probeWords[ln] != "")
                inferredWords[ln] = holeWords(inferredWords[ln] probeWords[ln])
            }
            restoreString(input)
          } else { code = code " "; i++ }
          continue
        }
      }
      code = code c; i++; continue
    }
    if (inStr) {
      if (c == "\\") { i += 2; continue }
      if (c == "{" && (interp || holeMode)) {
        if (interp == 2) unknownHoleStart = i
        if (!interp && !probeStart) {
          probeStart = i; probeLine = lineNumber
          probeDepth = interpDepth; probeNestedFile = nestedFile
          probeSavedCode = code; code = ""
          setProbeLine(line, i + 1)
        }
        hole = 1; code = code " "; i++; continue
      }
      if (c == "\"") {
        if (interpDepth > 0) {
          hole = outerHole[interpDepth]; interp = outerInterp[interpDepth]
          delete outerHole[interpDepth]; delete outerInterp[interpDepth]
          interpDepth--
        } else {
          inStr = 0; interp = 0; plainHoles = 0; nestedFile = ""; code = code "\"\""
        }
      }
      i++; continue
    }
    if (depth > 0) {
      if (two == "-/") { depth--; i += 2; continue }
      if (two == "/-") { depth++; i += 2; continue }
      i++; continue
    }
    if (inLine) { i++; continue }
    if (substr(line, i, LG) == G) {
      j = skipGuillemets(line, i)
      keepEscapes = mode == "import" || mode == "imports" || mode == "import-lines" || mode == "body"
      code = code (keepEscapes ? substr(line, i, j - i) : opaqueEscape(line, i, j))
      i = j; continue
    }
    if (two == "--") { inLine = 1; trailing = substr(line, i); i += 2; continue }
    if (two == "/-") { depth++; code = code " "; i += 2; continue }   # a comment separates tokens
    if (c == "\"") {
      inStr = 1; rawHashes = -1
      knownPrefix = interpolationStart(code, 1)
      interp = interpolationStart(code) || (holeMode && knownPrefix)
      plainHoles = interp && !holeMode && !knownPrefix
      # State 2 keeps track of an unknown prefix admitted by the top-level ! rule.
      if (holeMode && interp && !knownPrefix) interp = 2
      i++; continue
    }
    if (c == "r" && (j = rawLiteralQuote(line, i, code)) > i) {
      inStr = 1; rawHashes = j - i - 1; interp = 0; i = j + 1; continue
    }
    if (c == q && (j = charLiteralEnd(line, i, code)) > i) {
      code = code "''"; i = j; continue
    }
    code = code c; i++
  }
  if (holeMode && (lineNumber in inferredWords)) code = code inferredWords[lineNumber]
  if (mode == "sorry" || mode == "stable") {
    if (holeWords(code) != "" &&
        (mode == "stable" || trailing !~ /ALLOW_SORRY: .*#[0-9]+/))
      printf "%s:%d:%s\n", file, lineNumber, input
  } else if ((mode == "axiom" || mode == "stable_axiom")) {
    if ((hasToken(code, "axiom|opaque|unsafe", 1) ||
         code ~ /^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|noncomputable|scoped|local)[[:space:]]+)*constant([[:space:]]|$)/) &&
        (mode == "stable_axiom" || trailing !~ /ALLOW_AXIOM: .*#[0-9]+/))
      printf "%s:%d:%s\n", file, lineNumber, input
  } else if (mode == "root") {
    if (!rootLineOk(code)) printf "%s:%d:%s\n", file, lineNumber, input
  } else if (mode == "import" || mode == "imports") {
    import_code = import_code " " code
  } else if (mode == "import-lines") {
    nt = split(protectEscapes(code), toks, /[[:space:]]+/)
    for (k = 1; k <= nt && !hdone; k++) if (toks[k] != "") headerToken(toks[k], lineNumber)
  } else if (mode == "body") {
    if (!skipping) copyText(substr(line, last))
    if (!hdone) {
      nt = split(protectEscapes(code), toks, /[[:space:]]+/)
      for (k = 1; k <= nt && !hdone; k++) if (toks[k] != "") headerToken(toks[k], lineNumber)
    }
    sub(/[[:space:]]+$/, "", text)
    if (hdone && text != "") print text
  } else if (mode == "comparator-code") {
    if (code != "") printf "%s:%d:%s\n", file, lineNumber, code
  } else {
    print "lean-code-scan.awk: unknown mode '" mode "'" > "/dev/stderr"; exit 2
  }
}
END {
  if (holeMode) scanSourceFile()
  checkNestedInterpolation()
  if (mode == "import-lines" && hstate == 3) emitHeaderImport()
  if (mode == "import" && import_file != "" && moduleHasImport(import_code, import_target))
    printf "%s: forbidden import of %s\n", import_file, import_target
  if (mode == "imports" && import_file != "") emitImports(import_code)
  if (lexicalError) exit 2
}
function interpolationStart(code, knownOnly) {
  if (!knownOnly) return code ~ /[A-Za-z0-9_]![[:space:]]*$/
  if (holeMode && match(code, /throwError[[:space:]]*$/) &&
      !continuesIdent(code, RSTART - 1, 1, 1)) return 1
  # Another !-suffixed name may be a function or macro taking an ordinary string argument.
  return match(code, /(s|m|f|println|report(Dbg|EMatch)?Issue)![[:space:]]*$/) &&
         !continuesIdent(code, RSTART - 1, 1, 1)
}
# Bound speculative code to the fragment within the enclosing ordinary string. Truncate
# before lexing so a comment or a nested literal cannot consume the enclosing quote.
function setProbeLine(s, start,   k) {
  k = ordinaryQuote(s, start)
  probeAtQuote = k <= length(s)
  line = probeAtQuote ? substr(s, 1, k - 1) : s
  n = length(line)
}
# Index of the next quote in the ordinary-string reading, or beyond the line.
function ordinaryQuote(s, start,   k, c, end) {
  end = length(s)
  for (k = start; k <= end; k++) {
    c = substr(s, k, 1)
    if (c == "\\") { k++; continue }
    if (c == "\"") break
  }
  return k
}
function endsAtOrdinaryQuote(s, start,   rest, opener, quote) {
  rest = substr(s, start)
  if (rest ~ /^[[:space:]]*"/) return 1
  if (!match(rest, /^[[:space:]]*(--|\/-)/)) return 0
  opener = substr(rest, RLENGTH - 1, 2)
  rest = substr(rest, RLENGTH + 1)
  quote = ordinaryQuote(rest, 1)
  return quote <= length(rest) &&
         (opener == "--" || index(substr(rest, 1, quote - 1), "-/") == 0)
}
# Resume the ordinary-string reading at the first character after the candidate's opening brace.
function restoreString(input,   k) {
  for (k in probeWords) delete probeWords[k]
  line = input; n = length(line)
  while (interpDepth > probeDepth) {
    delete outerHole[interpDepth]; delete outerInterp[interpDepth]
    interpDepth--
  }
  i = probeStart + 1; probeStart = 0
  rawHashes = -1; interp = 0; hole = 0; holeStr = 0; holeCmt = 0
  inLine = 0; trailing = ""; nestedFile = probeNestedFile; code = probeSavedCode
}
function holeWords(s,   words) {
  words = ""
  if (s ~ /(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)/) words = words " sorry "
  if (s ~ /(^|[^A-Za-z0-9_])admit([^A-Za-z0-9_]|$)/) words = words " admit "
  if (hasToken(s, "sorryAx", 0)) words = words " sorryAx "
  return words
}
function rawLiteralQuote(s, i, code,   j) {
  if (code != "" && substr(code, length(code), 1) ~ /[A-Za-z0-9_.!?]/) return i
  j = i + 1
  while (substr(s, j, 1) == "#") j++
  return substr(s, j, 1) == "\"" ? j : i
}
# Index past a character literal, or i if this apostrophe does not open one.
function charLiteralEnd(s, i, code,   prev, c) {
  prev = (code == "") ? "" : substr(code, length(code), 1)
  if (prev ~ /[A-Za-z0-9_.!?]/ || prev == q) return i
  c = substr(s, i + 1, 1)
  if ((c in seqlen) && substr(s, i + 1 + seqlen[c], 1) == q) return i + 2 + seqlen[c]
  if (c == "\\" && substr(s, i + 3, 1) == q) return i + 4
  if (c != q && substr(s, i + 2, 1) == q) return i + 3
  return i
}
function checkNestedInterpolation() {
  if (nestedFile == "" || mode == "import-lines") return
  printf "%s: unterminated nested interpolation\n", nestedFile > "/dev/stderr"
  lexicalError = 1
}
# The code-stream token for the escaped identifier `«…»` spanning [i, j): the opaque `«x»`, except
# that in the sorry modes `«sorryAx»` names the axiom behind `sorry` and appears as ` sorryAx `, a
# whole token visible to the sorry rule whatever follows the closing guillemet.
function opaqueEscape(s, i, j) {
  return ((mode == "sorry" || mode == "stable" || mode == "comparator-code") && substr(s, i + LG, j - i - LG - LGC) == "sorryAx") ? " sorryAx " : "«x»"
}
# True if `s` (a line's code stream) holds one of `words` (an alternation of names) as a whole
# token: neither the character before it nor the one after it continues an identifier. With
# `dotJoins`, a `.` before it also makes it a name component: a keyword after `.` is part of a
# longer name, whereas `_root_.sorryAx` still names the axiom.
function hasToken(s, words, dotJoins,   pos, at) {
  pos = 1
  while (match(substr(s, pos), words)) {
    at = pos + RSTART - 1
    if (!continuesIdent(s, at - 1, 1, dotJoins) && !continuesIdent(s, at + RLENGTH, 0, 0)) return 1
    pos = at + 1
  }
  return 0
}
# Whether the token candidate next to index i of s is part of a longer Lean name. After it (i is
# the first byte after the token): the next character is a name character. Before it (i is the
# last byte before the token): with `dot`, a `.` makes a keyword a name component; otherwise the
# token continues a name only if the run of name characters ending at i holds a character that can
# start a name, because Lean starts a name only there (`foo!sorryAx`, `h'axiom`, `x₁sorryAx` are
# single names; `!sorryAx`, `0sorryAx`, `₁ sorryAx` are not). The classes follow Lean 4.37's
# `isLetterLike` and `isSubScriptAlnum` (`nameClass`).
function continuesIdent(s, i, before, dot,   k, j) {
  if (i < 1 || i > length(s)) return 0
  if (!before) return nameClass(s, i) != ""
  if (dot && substr(s, i, 1) == ".") return 1
  while (i >= 1) {
    j = charStart(s, i); k = nameClass(s, j)
    if (k == "") return 0
    if (k == "F") return 1
    i = j - 1
  }
  return 0
}
# The index of the first byte of the character whose last byte is at index i (byte mode); i itself
# for ASCII and in character mode. Membership is tested before indexing `ord`.
function charStart(s, i,   b) {
  while (i > 1) { b = substr(s, i, 1); if (!(b in ord) || ord[b] >= 192) break; i-- }
  return i
}
# The class of the character starting at index i of s as part of a Lean name: "F" if it can start
# a name (ASCII letter, `_`, letter-like), "R" if it can only continue one (digit, `'`, `!`, `?`,
# subscript), "" otherwise. A non-ASCII character is decoded in byte mode; in character mode it is
# "" (fails closed: the token counts).
function nameClass(s, i,   c, cp) {
  c = substr(s, i, 1)
  if (c ~ /[A-Za-z_]/) return "F"
  if (c ~ /[0-9'!?]/) return "R"
  if (!(c in seqlen)) return ""
  cp = codePointAt(s, i)
  if ((cp >= 192 && cp <= 214) || (cp >= 216 && cp <= 246) || (cp >= 248 && cp <= 383) ||
      (cp >= 913 && cp <= 927) || (cp >= 929 && cp <= 930) || (cp >= 932 && cp <= 937) ||
      (cp >= 945 && cp <= 954) || (cp >= 956 && cp <= 1019) || (cp >= 7936 && cp <= 8190) ||
      (cp >= 8448 && cp <= 8527) || (cp >= 119964 && cp <= 120223)) return "F"
  if ((cp >= 7522 && cp <= 7530) || (cp >= 8320 && cp <= 8329) || (cp >= 8336 && cp <= 8348) ||
      cp == 11388) return "R"
  return ""
}
# The code point of the UTF-8 sequence whose lead byte is at index i of s (byte mode), or -1.
function codePointAt(s, i,   b, n, cp, k) {
  b = substr(s, i, 1)
  if (!(b in seqlen)) return -1
  n = seqlen[b]; cp = ord[b] % (n == 2 ? 32 : (n == 3 ? 16 : 8))
  for (k = 1; k < n; k++) {
    b = substr(s, i + k, 1)
    if (!(b in ord) || ord[b] >= 192) return -1
    cp = cp * 64 + ord[b] - 128
  }
  return cp
}
function hashes(k,   s) { s = ""; while (k-- > 0) s = s "#"; return s }
# Index just past the `»` closing the `«` at position i (end of line if unterminated).
function skipGuillemets(s, i,   k) {
  k = index(substr(s, i + LG), GC)
  return (k == 0) ? length(s) + 1 : i + LG + k - 1 + LGC
}
function rootLineOk(s,   toks, nt, k, t) {
  nt = split(s, toks, /[[:space:]]+/); k = 1
  if (nt > 0 && toks[1] == "") k = 2                 # leading whitespace
  if (nt > 0 && toks[nt] == "") nt--                 # trailing whitespace
  if (k > nt) return 1                               # blank
  if (k == nt && toks[k] == "module") return 1
  while (k <= nt && (toks[k] == "public" || toks[k] == "private" || toks[k] == "meta")) k++
  if (k + 1 != nt || toks[k] != "import") return 0   # `import` and exactly one module name
  t = toks[nt]
  gsub(/«[^»]*»/, "X", t)
  if (t ~ /^[.0-9]/ || t ~ /\.$/ || t ~ /\.\./) return 0
  if (t ~ /[][(){}<>:;,=+*\/\\|&^%$#@~`"-]/) return 0
  return 1
}
# True if `s` (an accumulated code stream) imports `target` or a module dotted under it,
# honouring `module`/`public`/`meta`/`all` import modifiers and a whole-name `«target»` escape.
# A partially escaped dotted name (`TDA.«Probability».SamplingCoverage`) still matches via the
# substr prefix check once normalizeEscapedModule below would unescape it — but this function
# compares raw tokens, so it only recognises `target` escaped as a whole; callers that need the
# general case use emitImports, whose output is already normalized.
function moduleHasImport(s, target,   toks, nt, i, k, module, escaped_target) {
  nt = split(s, toks, /[[:space:]]+/)
  escaped_target = G target GC
  for (i = 1; i <= nt; i++) {
    k = i
    if (toks[k] == "module") k++
    if (toks[k] == "public") k++
    if (toks[k] == "meta") k++
    if (toks[k] != "import") continue
    k++
    if (toks[k] == "all") k++
    if (k > nt) continue
    module = toks[k]
    if (module == target || substr(module, 1, length(target) + 1) == target "." ||
        module == escaped_target || substr(module, 1, length(escaped_target) + 1) == escaped_target ".")
      return 1
  }
  return 0
}
# Prints each direct imported module name in `s` (an accumulated code stream), one per line,
# with every `«…»` escape unescaped (normalizeEscapedModule) so a caller comparing against
# plain dotted module names recognises `import «Foo».Bar` and `import Foo.«Bar»` the same as
# `import Foo.Bar`.
function emitImports(s,   toks, nt, i, k, module) {
  nt = split(protectEscapes(s), toks, /[[:space:]]+/)
  for (i = 1; i <= nt; i++) {
    if (toks[i] != "import") continue
    k = i + 1
    if (toks[k] == "all") k++
    if (k > nt || toks[k] == "") continue
    module = toks[k]
    # A line comment can separate the components of a dotted module name on consecutive
    # non-comment tokens; rejoin spaces around a leading/trailing dot.
    while (k < nt && (module ~ /\.$/ || toks[k + 1] ~ /^\./)) { k++; module = module toks[k] }
    gsub(SENTINEL, " ", module)
    print normalizeEscapedModule(module)
  }
}
# A `«…»` escape may itself contain whitespace (a legal Lean identifier character); protect it
# with a sentinel byte before splitting on whitespace, exactly as Lean's own lexer would still
# see one token; callers restore the spaces once a module token is isolated.
function protectEscapes(s,   protected, i, n, j, escaped) {
  protected = ""; n = length(s); i = 1
  while (i <= n) {
    if (substr(s, i, LG) == G) {
      j = skipGuillemets(s, i)
      escaped = substr(s, i, j - i); gsub(/[[:space:]]/, SENTINEL, escaped)
      protected = protected escaped; i = j
    } else {
      protected = protected substr(s, i, 1); i++
    }
  }
  return protected
}
# mode=body: a comment and the blanks around it count as one space, so that adding, editing or
# removing a comment inside a line leaves the printed text unchanged. Indentation is kept.
function joinAtComment() {
  if (joined || text !~ /[^[:space:]]/) return
  sub(/[[:space:]]+$/, "", text); text = text " "; joined = 1
}
function copyText(s) {
  if (joined) sub(/^[[:space:]]+/, "", s)
  if (s == "") return
  text = text s; joined = 0
}
# mode=import-lines: feeds one code token of the module header with its line. hstate 0 expects
# a header item, 1 a module name or `all` after `import`, 2 a module name after `import all`,
# 3 has read a module name that a following `.Name` token (or its own trailing dot) may extend.
# The first token that fits none of these ends the header (hdone).
function headerToken(t, ln) {
  if (hstate == 3) {
    if (hmod ~ /\.$/ || t ~ /^\./) { hmod = hmod t; return }
    emitHeaderImport()
  }
  if (hstate == 1 && t == "all") { hstate = 2; return }
  if (hstate == 1 || hstate == 2) { hmod = t; hstate = 3; return }
  if (t == "import") { hstate = 1; himpline = ln; return }
  if (mode == "body" && (t == "module" || t == "prelude")) print t
  if (t == "module" || t == "prelude" || t == "public" || t == "private" || t == "meta") return
  hdone = 1
}
function emitHeaderImport(   module) {
  hstate = 0
  if (mode == "body") return
  module = hmod; gsub(SENTINEL, " ", module)
  printf "%s:%d:%s\n", import_file, himpline, normalizeEscapedModule(module)
}
# Strips every `«…»` escape in a dotted module name down to its body (`«Foo».«Bar»` ->
# `Foo.Bar`), matching Lean's own treatment of `«…»` as syntax for writing an identifier that
# may contain characters an unescaped identifier cannot, not a different identifier.
function normalizeEscapedModule(s,   start, after_open, close_rel, close_start, close_next, body) {
  while ((start = index(s, G)) > 0) {
    after_open = start + LG
    close_rel = index(substr(s, after_open), GC)
    if (close_rel == 0) break
    close_start = after_open + close_rel - 1
    body = substr(s, after_open, close_start - after_open)
    close_next = close_start + LGC
    s = substr(s, 1, start - 1) body substr(s, close_next)
  }
  return s
}
