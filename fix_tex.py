import argparse
import re
from pathlib import Path


def clean_tex(text: str) -> str:
    # Remove stray dollar signs that wrap structural LaTeX commands.
    structural = (
        r"\\(?:begin|end|section|subsection|subsubsection|appendix|bibitem|"
        r"usepackage|documentclass|geometry|definecolor|lstdefinelanguage|"
        r"newtheorem|theoremstyle|newcommand|title|author|date|maketitle|"
        r"tableofcontents|newpage|centering|vspace|hrule|hfill|caption|label|"
        r"toprule|midrule|bottomrule)"
    )
    text = re.sub(
        r"\$(" + structural + r"(?:\[[^\]]*\])?(?:\{[^}]*\})*)\$",
        r"\1",
        text,
    )
    text = re.sub(r"\$(" + structural + r")", r"\1", text)
    text = re.sub(r"(\\end\{[^}]+\})\$", r"\1", text)

    # At end of a line, a single backslash is a broken table row terminator.
    text = re.sub(r"(?<!\\)\\(?=[ \t]*(?:\r?\n))", r"\\\\", text)

    # Fix umlauts and accents in prose and bibliography entries.
    replacements = {
        'G"odel': r'G\"odel',
        '"Uber': r'\"Uber',
        'S"atze': r'S\"atze',
        'Benzm"uller': r'Benzm\"uller',
        'N=ag=arjuna': r'N\=ag\=arjuna',
        'D=ogen': r'D\=ogen',
        'Genj=ok=oan': r'Genj\=ok\=oan',
        "'S=unyat=a": r"\'S\=unyat\=a",
        '=Ad{n}ava': r'\=A\d{n}ava',
        r'Sa\d{m}s=ara': r'Sa\d{m}s\=ara',
        r'Nirv=a\d{n}a': r'Nirv\=a\d{n}a',
    }
    for malformed, fixed in replacements.items():
        text = text.replace(malformed, fixed)

    # Normalize common Lean 4 placeholder corruptions.
    text = text.replace("Real.exp_pos *, ?*", "Real.exp_pos _, ?_")
    text = text.replace("Real.exp_pos , ?", "Real.exp_pos _, ?_")

    return text


def main() -> None:
    parser = argparse.ArgumentParser(description="Clean known corruption in a LaTeX file.")
    parser.add_argument("input", nargs="?", type=Path, help="Input .tex file")
    parser.add_argument("output", nargs="?", type=Path, help="Output .tex file")
    args = parser.parse_args()

    base_dir = Path(__file__).resolve().parent
    input_path = args.input or base_dir / "main.tex"
    output_path = args.output or base_dir / "main_clean.tex"

    text = input_path.read_text(encoding="utf-8")
    cleaned = clean_tex(text)
    output_path.write_text(cleaned, encoding="utf-8")
    print(f"Saved cleaned file to {output_path}")


if __name__ == "__main__":
    main()