//! Names the elaborator refers to directly, interned once.
use crate::name::{Name, Names};

macro_rules! known {
    ($($field:ident = $s:literal),* $(,)?) => {
        #[derive(Clone, Debug)]
        pub struct Known { $(pub $field: Name),* }
        impl Known {
            pub fn new(names: &mut Names) -> Known {
                Known { $($field: names.of($s)),* }
            }
        }
    };
}

known! {
    nat = "Nat",
    nat_zero = "Nat.zero",
    nat_succ = "Nat.succ",
    nat_add = "Nat.add",
    nat_sub = "Nat.sub",
    nat_mul = "Nat.mul",
    nat_div = "Nat.div",
    nat_mod = "Nat.mod",
    nat_pow = "Nat.pow",
    nat_gcd = "Nat.gcd",
    nat_beq = "Nat.beq",
    nat_ble = "Nat.ble",
    nat_land = "Nat.land",
    nat_lor = "Nat.lor",
    nat_xor = "Nat.xor",
    nat_shl = "Nat.shiftLeft",
    nat_shr = "Nat.shiftRight",
    bool_true = "Bool.true",
    bool_false = "Bool.false",
    hadd = "HAdd.hAdd",
    of_nat = "OfNat.ofNat",
    of_nat_class = "OfNat",
    inst_of_nat_nat = "instOfNatNat",
    dite = "dite",
    ite = "ite",
    acc_rec = "Acc.rec",
    wf_rec = "WellFounded.rec",
    string = "String",
    char = "Char",
    out_param = "outParam",
    semi_out_param = "semiOutParam",
    opt_param = "optParam",
    auto_param = "autoParam",
    eq = "Eq",
    eq_refl = "Eq.refl",
    heq = "HEq",
    sort_u = "u",
    coe_t = "CoeT",
    coe_fun = "CoeFun",
    coe_sort = "CoeSort",
    true_ = "True",
    false_ = "False",
    unit = "Unit",
    punit = "PUnit",
    id = "id",
    inst_implicit_marker = "_inst",
    sorry_ax = "sorryAx",
    decidable = "Decidable",
    lift = "liftCoeM",
    tc_param = "_tc",
    private_prefix = "_private",
    root_prefix = "_root_",
    function = "Function",
    fun_info_param = "_funInfo",
}
