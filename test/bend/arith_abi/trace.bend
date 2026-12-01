import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Executable differential trace runner for Phase 0 (`arith_abi`).
# Usage:
#   bend test/bend/arith_abi/trace.bend "<cmd> <args...>" ...
#   bend test/bend/arith_abi/trace.bend file <path>
#   bend test/bend/arith_abi/trace.bend -- --file <path>
# Emits deterministic trace lines to compare against Go `//go:build bendrules` tests.

def parse_nat(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def show_u256(u: M.U256) -> String:
  match u:
    case M.U4{l0, l1, l2, l3}:
      Nat.show(l0) ++ "," ++ Nat.show(l1) ++ "," ++ Nat.show(l2) ++ "," ++ Nat.show(l3)

def show_maybe_bool(mb: Maybe<&2, Bool>) -> String:
  match mb:
    case None{}:
      "None"
    case Some{b}:
      Bool.show(b)

def make_int_branch(is_neg: Bool, mag: Nat) -> Arith.Int:
  match is_neg:
    case True{}:
      Arith.Int.neg_of_nat(mag)
    case False{}:
      Arith.Pos{mag}

def make_int_from_parts(sign: String, mag: Nat) -> Arith.Int:
  make_int_branch(String.eq(sign, "neg"), mag)

def make_bool_hi(nz: Nat) -> List<&2, Nat>:
  match nz:
    case 0n:
      List.replicate(Nat, 31n, 0n)
    case 1n+p:
      List.append(&2, Nat, List.replicate(Nat, 30n, 0n), [1n+p])

def eval_divmod_pair(qr: Nat & Nat) -> String:
  (q, r) = qr
  "divmod q=" ++ Nat.show(q) ++ " r=" ++ Nat.show(r)

def eval_divmod(args: List<&2, String>) -> String:
  match args:
    case a <> b <> Nil{}:
      eval_divmod_pair(M.model_divmod(parse_nat(a), parse_nat(b)))
    case _:
      "err divmod"

def eval_fdiv(args: List<&2, String>) -> String:
  match args:
    case sg <> mag <> b <> Nil{}:
      "fdiv " ++ Arith.Int.show(M.model_floor_div(make_int_from_parts(sg, parse_nat(mag)), parse_nat(b)))
    case _:
      "err fdiv"

def eval_tdiv(args: List<&2, String>) -> String:
  match args:
    case sg <> mag <> b <> Nil{}:
      "tdiv " ++ Arith.Int.show(M.model_trunc_div(make_int_from_parts(sg, parse_nat(mag)), parse_nat(b)))
    case _:
      "err tdiv"

def eval_uadd(args: List<&2, String>) -> String:
  match args:
    case base <> a0 <> a1 <> a2 <> a3 <> b0 <> b1 <> b2 <> b3 <> Nil{}:
      +res = M.u256_add(parse_nat(base),
               M.U4{parse_nat(a0), parse_nat(a1), parse_nat(a2), parse_nat(a3)},
               M.U4{parse_nat(b0), parse_nat(b1), parse_nat(b2), parse_nat(b3)})
      "uadd " ++ show_u256(M.add_res_val(res)) ++ " c=" ++ Nat.show(M.add_res_carry(res))
    case _:
      "err uadd"

def eval_usub(args: List<&2, String>) -> String:
  match args:
    case base <> a0 <> a1 <> a2 <> a3 <> b0 <> b1 <> b2 <> b3 <> Nil{}:
      +res = M.u256_sub(parse_nat(base),
               M.U4{parse_nat(a0), parse_nat(a1), parse_nat(a2), parse_nat(a3)},
               M.U4{parse_nat(b0), parse_nat(b1), parse_nat(b2), parse_nat(b3)})
      "usub " ++ show_u256(M.sub_res_val(res)) ++ " b=" ++ Nat.show(M.sub_res_borrow(res))
    case _:
      "err usub"

def eval_umul(args: List<&2, String>) -> String:
  match args:
    case base <> a0 <> a1 <> a2 <> a3 <> b0 <> b1 <> b2 <> b3 <> Nil{}:
      +res = M.u256_mul(parse_nat(base),
               M.U4{parse_nat(a0), parse_nat(a1), parse_nat(a2), parse_nat(a3)},
               M.U4{parse_nat(b0), parse_nat(b1), parse_nat(b2), parse_nat(b3)})
      "umul " ++ show_u256(M.mul_res_val(res)) ++ " ov=" ++ Bool.show(M.mul_res_overflow(res))
    case _:
      "err umul"

def eval_bytes(args: List<&2, String>) -> String:
  match args:
    case ks <> rads <> ns <> Nil{}:
      +k = parse_nat(ks)
      +rad = parse_nat(rads)
      +n = parse_nat(ns)
      +fixed = M.to_bytes_be(k, rad, n)
      +minimal = M.to_minimal_bytes(k, rad, n)
      "bytes fixed=" ++ Nat.show(List.length(&2, Nat, fixed))
        ++ " min=" ++ Nat.show(List.length(&2, Nat, minimal))
        ++ " rt=" ++ Nat.show(M.from_bytes_be(rad, fixed))
    case _:
      "err bytes"

def eval_bech10(args: List<&2, String>) -> String:
  match args:
    case b0 <> b1 <> b2 <> b3 <> b4 <> b5 <> b6 <> b7 <> b8 <> b9 <> extra <> Nil{}:
      +bs = {[parse_nat(b0), parse_nat(b1), parse_nat(b2), parse_nat(b3), parse_nat(b4),
              parse_nat(b5), parse_nat(b6), parse_nat(b7), parse_nat(b8), parse_nat(b9)] : List<&2, Nat>}
      +gs = M.bech32_encode_groups(bs)
      rt = M.nat_list_eq(M.bech32_decode_groups(gs), bs)
      len_extra = List.length(&2, Nat, M.bech32_decode_groups(List.append(&2, Nat, gs, [parse_nat(extra)])))
      "bech10 rt=" ++ Bool.show(rt) ++ " len=" ++ Nat.show(len_extra)
    case _:
      "err bech10"

def eval_alias2(args: List<&2, String>) -> String:
  match args:
    case buf <> o0 <> l0 <> o1 <> l1 <> Nil{}:
      ok = M.abi_check_dynamic_elements(parse_nat(buf),
             [M.DE{parse_nat(o0), parse_nat(l0)}, M.DE{parse_nat(o1), parse_nat(l1)}])
      "alias2 ok=" ++ Bool.show(ok)
    case _:
      "err alias2"

def eval_bool(args: List<&2, String>) -> String:
  match args:
    case nz <> lo <> Nil{}:
      "bool " ++ show_maybe_bool(M.abi_decode_bool(M.Word{make_bool_hi(parse_nat(nz)), parse_nat(lo)}))
    case _:
      "err bool"

def eval_trail(args: List<&2, String>) -> String:
  match args:
    case extra_n <> Nil{}:
      +packed = M.abi_pack_args([M.ArgBool{True{}}])
      +extra = List.replicate(Nat, parse_nat(extra_n), 0n)
      +raw = List.append(&2, Nat, [1n, 2n, 3n, 4n], List.append(&2, Nat, packed, extra))
      "trail ok=" ++ Bool.show(M.abi_check_no_trailing_bytes([M.TBool{}], raw))
    case _:
      "err trail"

def eval_arr2(args: List<&2, String>) -> String:
  match args:
    case l0 <> l1 <> Nil{}:
      +head = M.abi_pack_fixed_dyn_array_head([
                List.replicate(Nat, parse_nat(l0), 0n),
                List.replicate(Nat, parse_nat(l1), 0n)])
      w0 = Maybe.default(&2, Nat, List.head(&2, Nat, head), 0n)
      "arr2 head=" ++ Nat.show(List.length(&2, Nat, head)) ++ " first=" ++ Nat.show(w0)
    case _:
      "err arr2"

def eval_amt(args: List<&2, String>) -> String:
  match args:
    case digits <> Nil{}:
      "amt ok=" ++ Bool.show(M.amount_digits_valid(parse_nat(digits)))
    case _:
      "err amt"

def dispatch_13(hit: Bool, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_amt(args)
    case False{}:
      "err unknown"

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_arr2(args)
    case False{}:
      dispatch_13(String.eq(cmd, "amt"), args)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_trail(args)
    case False{}:
      dispatch_12(String.eq(cmd, "arr2"), cmd, args)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_bool(args)
    case False{}:
      dispatch_11(String.eq(cmd, "trail"), cmd, args)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_alias2(args)
    case False{}:
      dispatch_10(String.eq(cmd, "bool"), cmd, args)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_bech10(args)
    case False{}:
      dispatch_9(String.eq(cmd, "alias2"), cmd, args)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_bytes(args)
    case False{}:
      dispatch_8(String.eq(cmd, "bech10"), cmd, args)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_umul(args)
    case False{}:
      dispatch_7(String.eq(cmd, "bytes"), cmd, args)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_usub(args)
    case False{}:
      dispatch_6(String.eq(cmd, "umul"), cmd, args)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_uadd(args)
    case False{}:
      dispatch_5(String.eq(cmd, "usub"), cmd, args)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_tdiv(args)
    case False{}:
      dispatch_4(String.eq(cmd, "uadd"), cmd, args)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_fdiv(args)
    case False{}:
      dispatch_3(String.eq(cmd, "tdiv"), cmd, args)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>) -> String:
  match hit:
    case True{}:
      eval_divmod(args)
    case False{}:
      dispatch_2(String.eq(cmd, "fdiv"), cmd, args)

def dispatch_cmd(+cmd: String, args: List<&2, String>) -> String:
  dispatch_1(String.eq(cmd, "divmod"), cmd, args)

def eval_tokens(toks: List<&2, String>) -> String:
  match toks:
    case Nil{}:
      ""
    case cmd <> args:
      dispatch_cmd(cmd, args)

def eval_line_go(empty: Bool, t: String) -> String:
  match empty:
    case True{}:
      ""
    case False{}:
      eval_tokens(String.split(t, ' '))

def eval_line(line: String) -> String:
  +t = String.trim(line)
  eval_line_go(String.is_empty(t), t)

def print_if_nonempty(empty: Bool, out: String) -> IO(Unit):
  match empty:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.print(out)

def print_lines(lines: List<&2, String>) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case h <> t:
      +out = eval_line(h)
      do IO<Unit>:
        print_if_nonempty(String.is_empty(out), out)
        print_lines(t)

def run_file_read(fr: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f2, res) = fr
  do IO<Unit>:
    content : String <- IO.pass(String, res)
    File.close(f2)
    print_lines(String.lines(content))

def run_file(path: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(path, "r"))
    fr : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048576)
    run_file_read(fr)

def to_data_list(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      h <> to_data_list(t)

def run_args_maybe_file(is_file: Bool, path: String, fallback: List<&2, String>) -> IO(Unit):
  match is_file:
    case True{}:
      run_file(path)
    case False{}:
      print_lines(fallback)

def run_args(args: List<&2, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case +flag <> +path <> Nil{}:
      is_file = Bool.or(String.eq(flag, "file"), String.eq(flag, "--file"))
      run_args_maybe_file(is_file, path, [flag, path])
    case other:
      print_lines(other)

def main() -> IO(Unit):
  do IO<Unit>:
    argv : List<String> <- IO.args()
    run_args(List.tail(&2, String, to_data_list(argv)))
