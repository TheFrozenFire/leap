import JS.Json

open JS

private def decode (text : String) : Except String JS.Module :=
  Lean.Json.parse text >>= JS.Module.ofJson

#guard (decode "{\"body\":[],\"exports\":[]}").isOk
#guard (decode "{\"body\":[],\"exports\":[],\"extra\":null}").isOk == false
#guard match decode "{\"body\":[{\"tag\":\"empty\",\"args\":[null]}],\"exports\":[]}" with
  | .error e => e == "$.body[0]: empty: expected 0 arguments, got 1"
  | _ => false
#guard match decode "{\"body\":[{\"tag\":\"unknown\",\"args\":[]}],\"exports\":[]}" with
  | .error e => e == "$.body[0]: unknown Stmt constructor unknown"
  | _ => false
#guard match Decode.jsString "$.literal" (.arr #[.num 65536]) with
  | .error e => e == "$.literal[0]: code unit exceeds 65535"
  | _ => false
#guard match Decode.number "$.literal" (.str "8000000000000000") with
  | .ok n => n.bits == 0x8000000000000000
  | _ => false
#guard (Decode.number "$" (.str "000000000000000A")).isOk == false
#guard (Decode.number "$" (.str "0")).isOk == false
#guard (Decode.pair Decode.string Decode.string "$" (.arr #[.str "x"])).isOk == false
#guard match Decode.expr "$" (.mkObj [("tag", .str "undefined"), ("args", .arr #[])]) with
  | .ok .undefined => true
  | _ => false
