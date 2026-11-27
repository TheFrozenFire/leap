module

public import Lean.Parser
public import Lean.PrettyPrinter.Formatter
public import Lean.PrettyPrinter.Parenthesizer

public meta section

open Lean Parser

@[run_parser_attribute_hooks]
def fixtureConst : Parser := leading_parser "alias-token"

@[run_parser_attribute_hooks]
def fixtureUnary (p : Parser) : Parser := leading_parser "(" >> p >> ")"

@[run_parser_attribute_hooks]
def fixtureBinary (p q : Parser) : Parser := leading_parser p >> "+" >> q

initialize register_parser_alias fixtureConst
initialize register_parser_alias fixtureUnary
initialize register_parser_alias fixtureBinary

initialize do
  Parser.registerAlias `fixtureCaptured ``fixtureConst (symbolNoAntiquot "captured-token")
  PrettyPrinter.Formatter.registerAlias `fixtureCaptured (PrettyPrinter.Formatter.symbolNoAntiquot.formatter "captured-token")
  PrettyPrinter.Parenthesizer.registerAlias `fixtureCaptured (PrettyPrinter.Parenthesizer.symbolNoAntiquot.parenthesizer "captured-token")
