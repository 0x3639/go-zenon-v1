import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 12 Phase 0 mutants in test/bend/arith_abi/.
# Every witness evaluates to True{} on the unmutated model and flips to False{}
# when its corresponding mutant is applied to model.bend.

# 1. floor-uses-trunc: FloorDiv(-1, 20) == -1 (not 0), FloorDiv(-21, 20) == -2, FloorDiv(-20, 20) == -1
def w_floor_uses_trunc() -> Bool:
  Bool.and(
    Arith.Int.is_eq(M.model_floor_div(Arith.Neg{0n}, 20n), Arith.Neg{0n}),
    Bool.and(
      Arith.Int.is_eq(M.model_floor_div(Arith.Neg{20n}, 20n), Arith.Neg{1n}),
      Arith.Int.is_eq(M.model_floor_div(Arith.Neg{19n}, 20n), Arith.Neg{0n})))

# 2. limb-carry-dropped: carry from limb 0 must propagate into limb 1
def w_limb_carry_dropped() -> Bool:
  +res = M.u256_add(16n, M.U4{15n, 0n, 0n, 0n}, M.U4{1n, 0n, 0n, 0n})
  Bool.and(Nat.is_eq(M.add_res_carry(res), 0n),
    M.u256_is_eq(M.add_res_val(res), M.U4{0n, 1n, 0n, 0n}))

# 3. sub-borrow-dropped: borrow from limb 0 must propagate into limb 1
def w_sub_borrow_dropped() -> Bool:
  +res = M.u256_sub(16n, M.U4{0n, 1n, 0n, 0n}, M.U4{1n, 0n, 0n, 0n})
  Bool.and(Nat.is_eq(M.sub_res_borrow(res), 0n),
    M.u256_is_eq(M.sub_res_val(res), M.U4{15n, 0n, 0n, 0n}))

# 4. zero-minimal-writes-0x00: ToMinimalBytes(0) must be empty [] (not [0x00])
def w_zero_minimal_writes_0x00() -> Bool:
  List.is_empty(&2, Nat, M.to_minimal_bytes(32n, 256n, 0n))

# 5. bech32-pad-false: 16 five-bit groups + 1 extra zero group must decode to 11 bytes (pad=true)
def w_bech32_pad_false() -> Bool:
  +g16 = M.bech32_encode_groups([20n, 230n, 99n, 24n, 198n, 49n, 140n, 99n, 24n, 198n])
  +g17 = List.append(&2, Nat, g16, [0n])
  Nat.is_eq(List.length(&2, Nat, M.bech32_decode_groups(g17)), 11n)

# 6. abi-aliasing-budget-skipped: two aliased 64-byte elements in a 96-byte buffer must be refused
def w_abi_aliasing_budget_skipped() -> Bool:
  Bool.not(M.abi_check_dynamic_elements(96n, [M.DE{0n, 64n}, M.DE{0n, 64n}]))

# 7. abi-aliasing-resets-decoded: cumulative decoded budget across multiple elements must not reset
def w_abi_aliasing_resets_decoded() -> Bool:
  Bool.and(
    Bool.not(M.abi_check_dynamic_elements(96n, [M.DE{0n, 64n}, M.DE{0n, 64n}])),
    Bool.not(M.abi_check_dynamic_elements(96n, [M.DE{0n, 40n}, M.DE{0n, 40n}, M.DE{0n, 40n}])))

# 8. abi-bool-ignores-high-bytes: non-zero byte in upper 31 bytes of ABI bool word must be refused
def w_abi_bool_ignores_high_bytes() -> Bool:
  dirty_hi = List.append(&2, Nat, List.replicate(Nat, 30n, 0n), [1n])
  Maybe.is_none(&2, Bool, M.abi_decode_bool(M.Word{dirty_hi, 1n}))

# 9. abi-trailing-bytes-ignored: any extra trailing byte after canonical ABI payload must be rejected
def w_abi_trailing_bytes_ignored() -> Bool:
  +packed = M.abi_pack_args([M.ArgBool{True{}}])
  +raw_clean = List.append(&2, Nat, [1n, 2n, 3n, 4n], packed)
  +raw_trail = List.append(&2, Nat, raw_clean, [0n])
  Bool.and(
    M.abi_check_no_trailing_bytes([M.TBool{}], raw_clean),
    Bool.not(M.abi_check_no_trailing_bytes([M.TBool{}], raw_trail)))

# 10. abi-dynamic-array-adds-head-offset: T[2] of dynamic elements has 2 inline offsets [64, 128], no outer 32
def w_abi_dynamic_array_adds_head_offset() -> Bool:
  M.nat_list_eq(M.abi_pack_fixed_dyn_array_head([[1n, 2n], [3n]]), [64n, 128n])

# 11. u256-mul-high-limb-dropped: B^2 * B^2 = B^4 overflows even though c4 (carry from limb 3) is 0
def w_u256_mul_high_limb_dropped() -> Bool:
  M.mul_res_overflow(M.u256_mul(16n, M.U4{0n, 0n, 1n, 0n}, M.U4{0n, 0n, 1n, 0n}))

# 12. amount-78-digits-accepted: 77 digits accepted, 78 digits rejected (MaxAmountDigits = 77)
def w_amount_78_digits_accepted() -> Bool:
  Bool.and(M.amount_digits_valid(77n), Bool.not(M.amount_digits_valid(78n)))

def all_witnesses() -> Bool:
  Bool.and(w_floor_uses_trunc(),
    Bool.and(w_limb_carry_dropped(),
      Bool.and(w_sub_borrow_dropped(),
        Bool.and(w_zero_minimal_writes_0x00(),
          Bool.and(w_bech32_pad_false(),
            Bool.and(w_abi_aliasing_budget_skipped(),
              Bool.and(w_abi_aliasing_resets_decoded(),
                Bool.and(w_abi_bool_ignores_high_bytes(),
                  Bool.and(w_abi_trailing_bytes_ignored(),
                    Bool.and(w_abi_dynamic_array_adds_head_offset(),
                      Bool.and(w_u256_mul_high_limb_dropped(),
                        w_amount_78_digits_accepted())))))))))))

def main() -> Bool:
  all_witnesses()
