module

public import ProfileTape1positive
public import ScaledBinding
public import ProfileFormula

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape1positive
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem at_add (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.add, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .add a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_atan (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.atan, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .atan a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_exp (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.exp, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .exp a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_input (t : Nat → Step) (i l r : Nat) (z : Nat) (h : t i = ⟨.input z, l, r⟩) :
    expression t i = MathExpr.varRef z := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_inv (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.inv, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .inv a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_literal (t : Nat → Step) (i l r : Nat) (z : Int) (h : t i = ⟨.literal z, l, r⟩) :
    expression t i = MathExpr.rational (ScaledGrid.rational z) := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_log (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.log, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .log a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_max (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.max, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .max a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_min (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.min, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .min a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_mul (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.mul, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .mul a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_neg (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.neg, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .neg a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_pi (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.pi, l, r⟩) :
    expression t i = MathExpr.pi := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_sqrt (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.sqrt, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .sqrt a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem formula_binary_congr {code : OpCode} {a b c d : MathExpr}
    (ha : a = c) (hb : b = d) :
    MathExpr.binary code a b = MathExpr.binary code c d :=
  congrArg₂ (MathExpr.binary code) ha hb

private theorem formula_unary_congr {code : OpCode} {a b : MathExpr} (h : a = b) :
    MathExpr.unary code a = MathExpr.unary code b :=
  congrArg (MathExpr.unary code) h

private theorem formula_rational_congr {a b : ℚ} (h : a = b) :
    MathExpr.rational a = MathExpr.rational b :=
  congrArg MathExpr.rational h

private theorem scaled_literal_fraction (z a b : Int) (hb : b ≠ 0)
    (hcross : z * b = a * ScaledGrid.scale) :
    ScaledGrid.rational z = (a : ℚ) / (b : ℚ) := by
  have hs : ScaledGrid.scale ≠ 0 := by decide
  rw [ScaledGrid.rational, ← Rat.divInt_eq_div z ScaledGrid.scale, ← Rat.divInt_eq_div a b]
  exact (Rat.divInt_eq_divInt_iff hs hb).2 hcross

local syntax "certify_profile_formula" : tactic

local macro_rules
  | `(tactic| certify_profile_formula) => `(tactic|
      as_aux_lemma =>
        first
        | apply formula_binary_congr <;> certify_profile_formula
        | apply formula_unary_congr <;> certify_profile_formula
        | apply formula_rational_congr
          as_aux_lemma => decide +kernel
        | rfl
        | conv_rhs =>
            rw [MathExpr.power]
            simp (config := { decide := true }) only
              [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ite_eq_left, ite_eq_right,
                dite_eq_left, dite_eq_right]
          certify_profile_formula)

private def e0 : MathExpr := MathExpr.rational ((0 : ℚ) / (1 : ℚ))
private theorem p0 : expression tape.fetch 0 = e0 :=
  (at_literal tape.fetch 0 0 0 (0 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (0 : Int) (0 : Int) (1 : Int) (by decide) (by decide)))

private def e1 : MathExpr := MathExpr.rational ((2 : ℚ) / (1 : ℚ))
private theorem p1 : expression tape.fetch 1 = e1 :=
  (at_literal tape.fetch 1 0 0 (18268770466636286477546060408953537745699156787200000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (18268770466636286477546060408953537745699156787200000000000000000000 : Int) (2 : Int) (1 : Int) (by decide) (by decide)))

private def e2 : MathExpr := MathExpr.pi
private theorem p2 : expression tape.fetch 2 = e2 :=
  at_pi tape.fetch 2 0 0 (by rfl)

private def e3 : MathExpr := MathExpr.binary .mul e1 e2
private theorem p3 : expression tape.fetch 3 = e3 :=
  at_mul tape.fetch 3 1 2 (by rfl) (by decide) p1 (by decide) p2

private def e4 : MathExpr := MathExpr.unary .sqrt e3
private theorem p4 : expression tape.fetch 4 = e4 :=
  at_sqrt tape.fetch 4 3 0 (by rfl) (by decide) p3

private def e5 : MathExpr := MathExpr.rational ((1 : ℚ) / (1 : ℚ))
private theorem p5 : expression tape.fetch 5 = e5 :=
  (at_literal tape.fetch 5 0 0 (9134385233318143238773030204476768872849578393600000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (9134385233318143238773030204476768872849578393600000000000000000000 : Int) (1 : Int) (1 : Int) (by decide) (by decide)))

private def e6 : MathExpr := MathExpr.binary .mul e4 e5
private theorem p6 : expression tape.fetch 6 = e6 :=
  at_mul tape.fetch 6 4 5 (by rfl) (by decide) p4 (by decide) p5

private def e7 : MathExpr := MathExpr.binary .add e5 e5
private theorem p7 : expression tape.fetch 7 = e7 :=
  at_add tape.fetch 7 5 5 (by rfl) (by decide) p5 (by decide) p5

private def e8 : MathExpr := MathExpr.unary .inv e1
private theorem p8 : expression tape.fetch 8 = e8 :=
  at_inv tape.fetch 8 1 0 (by rfl) (by decide) p1

private def e9 : MathExpr := MathExpr.binary .mul e7 e8
private theorem p9 : expression tape.fetch 9 = e9 :=
  at_mul tape.fetch 9 7 8 (by rfl) (by decide) p7 (by decide) p8

private def e10 : MathExpr := MathExpr.unary .inv e9
private theorem p10 : expression tape.fetch 10 = e10 :=
  at_inv tape.fetch 10 9 0 (by rfl) (by decide) p9

private def e11 : MathExpr := MathExpr.binary .mul e2 e10
private theorem p11 : expression tape.fetch 11 = e11 :=
  at_mul tape.fetch 11 2 10 (by rfl) (by decide) p2 (by decide) p10

private def e12 : MathExpr := MathExpr.unary .sqrt e11
private theorem p12 : expression tape.fetch 12 = e12 :=
  at_sqrt tape.fetch 12 11 0 (by rfl) (by decide) p11

private def e13 : MathExpr := MathExpr.varRef 8
private theorem p13 : expression tape.fetch 13 = e13 :=
  at_input tape.fetch 13 0 0 8 (by rfl)

private def e14 : MathExpr := MathExpr.binary .mul e3 e13
private theorem p14 : expression tape.fetch 14 = e14 :=
  at_mul tape.fetch 14 3 13 (by rfl) (by decide) p3 (by decide) p13

private def e15 : MathExpr := MathExpr.unary .atan e14
private theorem p15 : expression tape.fetch 15 = e15 :=
  at_atan tape.fetch 15 14 0 (by rfl) (by decide) p14

private def e16 : MathExpr := MathExpr.varRef 5
private theorem p16 : expression tape.fetch 16 = e16 :=
  at_input tape.fetch 16 0 0 5 (by rfl)

private def e17 : MathExpr := MathExpr.binary .mul e15 e16
private theorem p17 : expression tape.fetch 17 = e17 :=
  at_mul tape.fetch 17 15 16 (by rfl) (by decide) p15 (by decide) p16

private def e18 : MathExpr := MathExpr.unary .exp e17
private theorem p18 : expression tape.fetch 18 = e18 :=
  at_exp tape.fetch 18 17 0 (by rfl) (by decide) p17

private def e19 : MathExpr := MathExpr.binary .mul e12 e18
private theorem p19 : expression tape.fetch 19 = e19 :=
  at_mul tape.fetch 19 12 18 (by rfl) (by decide) p12 (by decide) p18

private def e20 : MathExpr := MathExpr.binary .min e6 e19
private theorem p20 : expression tape.fetch 20 = e20 :=
  at_min tape.fetch 20 6 19 (by rfl) (by decide) p6 (by decide) p19

private def e21 : MathExpr := MathExpr.unary .neg e0
private theorem p21 : expression tape.fetch 21 = e21 :=
  at_neg tape.fetch 21 0 0 (by rfl) (by decide) p0

private def e22 : MathExpr := MathExpr.binary .add e20 e21
private theorem p22 : expression tape.fetch 22 = e22 :=
  at_add tape.fetch 22 20 21 (by rfl) (by decide) p20 (by decide) p21

private def e23 : MathExpr := MathExpr.binary .max e22 e0
private theorem p23 : expression tape.fetch 23 = e23 :=
  at_max tape.fetch 23 22 0 (by rfl) (by decide) p22 (by decide) p0

private def e24 : MathExpr := MathExpr.rational ((10 : ℚ) / (1 : ℚ))
private theorem p24 : expression tape.fetch 24 = e24 :=
  (at_literal tape.fetch 24 0 0 (91343852333181432387730302044767688728495783936000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (91343852333181432387730302044767688728495783936000000000000000000000 : Int) (10 : Int) (1 : Int) (by decide) (by decide)))

private def e25 : MathExpr := MathExpr.rational ((9 : ℚ) / (4 : ℚ))
private theorem p25 : expression tape.fetch 25 = e25 :=
  (at_literal tape.fetch 25 0 0 (20552366774965822287239317960072729963911551385600000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (20552366774965822287239317960072729963911551385600000000000000000000 : Int) (9 : Int) (4 : Int) (by decide) (by decide)))

private def e26 : MathExpr := MathExpr.binary .mul e5 e16
private theorem p26 : expression tape.fetch 26 = e26 :=
  at_mul tape.fetch 26 5 16 (by rfl) (by decide) p5 (by decide) p16

private def e27 : MathExpr := MathExpr.binary .mul e26 e26
private theorem p27 : expression tape.fetch 27 = e27 :=
  at_mul tape.fetch 27 26 26 (by rfl) (by decide) p26 (by decide) p26

private def e28 : MathExpr := MathExpr.binary .add e25 e27
private theorem p28 : expression tape.fetch 28 = e28 :=
  at_add tape.fetch 28 25 27 (by rfl) (by decide) p25 (by decide) p27

private def e29 : MathExpr := MathExpr.unary .sqrt e28
private theorem p29 : expression tape.fetch 29 = e29 :=
  at_sqrt tape.fetch 29 28 0 (by rfl) (by decide) p28

private def e30 : MathExpr := MathExpr.unary .inv e29
private theorem p30 : expression tape.fetch 30 = e30 :=
  at_inv tape.fetch 30 29 0 (by rfl) (by decide) p29

private def e31 : MathExpr := MathExpr.binary .mul e24 e30
private theorem p31 : expression tape.fetch 31 = e31 :=
  at_mul tape.fetch 31 24 30 (by rfl) (by decide) p24 (by decide) p30

private def e32 : MathExpr := MathExpr.unary .log e31
private theorem p32 : expression tape.fetch 32 = e32 :=
  at_log tape.fetch 32 31 0 (by rfl) (by decide) p31

private def e33 : MathExpr := MathExpr.unary .inv e32
private theorem p33 : expression tape.fetch 33 = e33 :=
  at_inv tape.fetch 33 32 0 (by rfl) (by decide) p32

private def e34 : MathExpr := MathExpr.binary .mul e23 e33
private theorem p34 : expression tape.fetch 34 = e34 :=
  at_mul tape.fetch 34 23 33 (by rfl) (by decide) p23 (by decide) p33

private def e35 : MathExpr := MathExpr.binary .add e0 e34
private theorem p35 : expression tape.fetch 35 = e35 :=
  at_add tape.fetch 35 0 34 (by rfl) (by decide) p0 (by decide) p34

private def e36 : MathExpr := MathExpr.rational ((1400 : ℚ) / (1 : ℚ))
private theorem p36 : expression tape.fetch 36 = e36 :=
  (at_literal tape.fetch 36 0 0 (12788139326645400534282242286267476421989409751040000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (12788139326645400534282242286267476421989409751040000000000000000000000 : Int) (1400 : Int) (1 : Int) (by decide) (by decide)))

private def e37 : MathExpr := MathExpr.varRef 4
private theorem p37 : expression tape.fetch 37 = e37 :=
  at_input tape.fetch 37 0 0 4 (by rfl)

private def e38 : MathExpr := MathExpr.binary .mul e37 e37
private theorem p38 : expression tape.fetch 38 = e38 :=
  at_mul tape.fetch 38 37 37 (by rfl) (by decide) p37 (by decide) p37

private def e39 : MathExpr := MathExpr.binary .mul e38 e38
private theorem p39 : expression tape.fetch 39 = e39 :=
  at_mul tape.fetch 39 38 38 (by rfl) (by decide) p38 (by decide) p38

private def e40 : MathExpr := MathExpr.binary .mul e39 e39
private theorem p40 : expression tape.fetch 40 = e40 :=
  at_mul tape.fetch 40 39 39 (by rfl) (by decide) p39 (by decide) p39

private def e41 : MathExpr := MathExpr.binary .mul e40 e37
private theorem p41 : expression tape.fetch 41 = e41 :=
  at_mul tape.fetch 41 40 37 (by rfl) (by decide) p40 (by decide) p37

private def e42 : MathExpr := MathExpr.binary .mul e36 e41
private theorem p42 : expression tape.fetch 42 = e42 :=
  at_mul tape.fetch 42 36 41 (by rfl) (by decide) p36 (by decide) p41

private def e43 : MathExpr := MathExpr.binary .add e37 e5
private theorem p43 : expression tape.fetch 43 = e43 :=
  at_add tape.fetch 43 37 5 (by rfl) (by decide) p37 (by decide) p5

private def e44 : MathExpr := MathExpr.binary .mul e42 e43
private theorem p44 : expression tape.fetch 44 = e44 :=
  at_mul tape.fetch 44 42 43 (by rfl) (by decide) p42 (by decide) p43

private def e45 : MathExpr := MathExpr.rational ((22 : ℚ) / (1 : ℚ))
private theorem p45 : expression tape.fetch 45 = e45 :=
  (at_literal tape.fetch 45 0 0 (200956475132999151253006664498488915202690724659200000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (200956475132999151253006664498488915202690724659200000000000000000000 : Int) (22 : Int) (1 : Int) (by decide) (by decide)))

private def e46 : MathExpr := MathExpr.binary .add e0 e45
private theorem p46 : expression tape.fetch 46 = e46 :=
  at_add tape.fetch 46 0 45 (by rfl) (by decide) p0 (by decide) p45

private def e47 : MathExpr := MathExpr.binary .mul e44 e46
private theorem p47 : expression tape.fetch 47 = e47 :=
  at_mul tape.fetch 47 44 46 (by rfl) (by decide) p44 (by decide) p46

private def e48 : MathExpr := MathExpr.rational ((5 : ℚ) / (4 : ℚ))
private theorem p48 : expression tape.fetch 48 = e48 :=
  (at_literal tape.fetch 48 0 0 (11417981541647679048466287755595961091061972992000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (11417981541647679048466287755595961091061972992000000000000000000000 : Int) (5 : Int) (4 : Int) (by decide) (by decide)))

private def e49 : MathExpr := MathExpr.rational ((11 : ℚ) / (1 : ℚ))
private theorem p49 : expression tape.fetch 49 = e49 :=
  (at_literal tape.fetch 49 0 0 (100478237566499575626503332249244457601345362329600000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (100478237566499575626503332249244457601345362329600000000000000000000 : Int) (11 : Int) (1 : Int) (by decide) (by decide)))

private def e50 : MathExpr := MathExpr.binary .add e0 e49
private theorem p50 : expression tape.fetch 50 = e50 :=
  at_add tape.fetch 50 0 49 (by rfl) (by decide) p0 (by decide) p49

private def e51 : MathExpr := MathExpr.binary .mul e48 e50
private theorem p51 : expression tape.fetch 51 = e51 :=
  at_mul tape.fetch 51 48 50 (by rfl) (by decide) p48 (by decide) p50

private def e52 : MathExpr := MathExpr.binary .mul e51 e51
private theorem p52 : expression tape.fetch 52 = e52 :=
  at_mul tape.fetch 52 51 51 (by rfl) (by decide) p51 (by decide) p51

private def e53 : MathExpr := MathExpr.binary .mul e52 e52
private theorem p53 : expression tape.fetch 53 = e53 :=
  at_mul tape.fetch 53 52 52 (by rfl) (by decide) p52 (by decide) p52

private def e54 : MathExpr := MathExpr.binary .mul e53 e51
private theorem p54 : expression tape.fetch 54 = e54 :=
  at_mul tape.fetch 54 53 51 (by rfl) (by decide) p53 (by decide) p51

private def e55 : MathExpr := MathExpr.binary .mul e54 e54
private theorem p55 : expression tape.fetch 55 = e55 :=
  at_mul tape.fetch 55 54 54 (by rfl) (by decide) p54 (by decide) p54

private def e56 : MathExpr := MathExpr.binary .mul e47 e55
private theorem p56 : expression tape.fetch 56 = e56 :=
  at_mul tape.fetch 56 47 55 (by rfl) (by decide) p47 (by decide) p55

private def e57 : MathExpr := MathExpr.rational ((71 : ℚ) / (200 : ℚ))
private theorem p57 : expression tape.fetch 57 = e57 :=
  (at_literal tape.fetch 57 0 0 (3242706757827940849764425722589252949861600329728000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (3242706757827940849764425722589252949861600329728000000000000000000 : Int) (71 : Int) (200 : Int) (by decide) (by decide)))

private def e58 : MathExpr := MathExpr.unary .inv e57
private theorem p58 : expression tape.fetch 58 = e58 :=
  at_inv tape.fetch 58 57 0 (by rfl) (by decide) p57

private def e59 : MathExpr := MathExpr.binary .mul e56 e58
private theorem p59 : expression tape.fetch 59 = e59 :=
  at_mul tape.fetch 59 56 58 (by rfl) (by decide) p56 (by decide) p58

private def e60 : MathExpr := MathExpr.unary .log e59
private theorem p60 : expression tape.fetch 60 = e60 :=
  at_log tape.fetch 60 59 0 (by rfl) (by decide) p59

private def e61 : MathExpr := MathExpr.binary .mul e35 e60
private theorem p61 : expression tape.fetch 61 = e61 :=
  at_mul tape.fetch 61 35 60 (by rfl) (by decide) p35 (by decide) p60

private def e62 : MathExpr := MathExpr.unary .inv e14
private theorem p62 : expression tape.fetch 62 = e62 :=
  at_inv tape.fetch 62 14 0 (by rfl) (by decide) p14

private def e63 : MathExpr := MathExpr.binary .mul e5 e62
private theorem p63 : expression tape.fetch 63 = e63 :=
  at_mul tape.fetch 63 5 62 (by rfl) (by decide) p5 (by decide) p62

private def e64 : MathExpr := MathExpr.unary .atan e63
private theorem p64 : expression tape.fetch 64 = e64 :=
  at_atan tape.fetch 64 63 0 (by rfl) (by decide) p63

private def e65 : MathExpr := MathExpr.binary .mul e64 e26
private theorem p65 : expression tape.fetch 65 = e65 :=
  at_mul tape.fetch 65 64 26 (by rfl) (by decide) p64 (by decide) p26

private def e66 : MathExpr := MathExpr.unary .neg e65
private theorem p66 : expression tape.fetch 66 = e66 :=
  at_neg tape.fetch 66 65 0 (by rfl) (by decide) p65

private def e67 : MathExpr := MathExpr.unary .exp e66
private theorem p67 : expression tape.fetch 67 = e67 :=
  at_exp tape.fetch 67 66 0 (by rfl) (by decide) p66

private def e68 : MathExpr := MathExpr.binary .mul e4 e67
private theorem p68 : expression tape.fetch 68 = e68 :=
  at_mul tape.fetch 68 4 67 (by rfl) (by decide) p4 (by decide) p67

private def e69 : MathExpr := MathExpr.varRef 6
private theorem p69 : expression tape.fetch 69 = e69 :=
  at_input tape.fetch 69 0 0 6 (by rfl)

private def e70 : MathExpr := MathExpr.binary .mul e69 e8
private theorem p70 : expression tape.fetch 70 = e70 :=
  at_mul tape.fetch 70 69 8 (by rfl) (by decide) p69 (by decide) p8

private def e71 : MathExpr := MathExpr.binary .mul e70 e70
private theorem p71 : expression tape.fetch 71 = e71 :=
  at_mul tape.fetch 71 70 70 (by rfl) (by decide) p70 (by decide) p70

private def e72 : MathExpr := MathExpr.binary .add e25 e71
private theorem p72 : expression tape.fetch 72 = e72 :=
  at_add tape.fetch 72 25 71 (by rfl) (by decide) p25 (by decide) p71

private def e73 : MathExpr := MathExpr.unary .sqrt e72
private theorem p73 : expression tape.fetch 73 = e73 :=
  at_sqrt tape.fetch 73 72 0 (by rfl) (by decide) p72

private def e74 : MathExpr := MathExpr.unary .inv e73
private theorem p74 : expression tape.fetch 74 = e74 :=
  at_inv tape.fetch 74 73 0 (by rfl) (by decide) p73

private def e75 : MathExpr := MathExpr.binary .mul e24 e74
private theorem p75 : expression tape.fetch 75 = e75 :=
  at_mul tape.fetch 75 24 74 (by rfl) (by decide) p24 (by decide) p74

private def e76 : MathExpr := MathExpr.unary .log e75
private theorem p76 : expression tape.fetch 76 = e76 :=
  at_log tape.fetch 76 75 0 (by rfl) (by decide) p75

private def e77 : MathExpr := MathExpr.unary .inv e76
private theorem p77 : expression tape.fetch 77 = e77 :=
  at_inv tape.fetch 77 76 0 (by rfl) (by decide) p76

private def e78 : MathExpr := MathExpr.binary .mul e68 e77
private theorem p78 : expression tape.fetch 78 = e78 :=
  at_mul tape.fetch 78 68 77 (by rfl) (by decide) p68 (by decide) p77

private def e79 : MathExpr := MathExpr.binary .mul e64 e69
private theorem p79 : expression tape.fetch 79 = e79 :=
  at_mul tape.fetch 79 64 69 (by rfl) (by decide) p64 (by decide) p69

private def e80 : MathExpr := MathExpr.unary .neg e79
private theorem p80 : expression tape.fetch 80 = e80 :=
  at_neg tape.fetch 80 79 0 (by rfl) (by decide) p79

private def e81 : MathExpr := MathExpr.unary .exp e80
private theorem p81 : expression tape.fetch 81 = e81 :=
  at_exp tape.fetch 81 80 0 (by rfl) (by decide) p80

private def e82 : MathExpr := MathExpr.unary .neg e81
private theorem p82 : expression tape.fetch 82 = e82 :=
  at_neg tape.fetch 82 81 0 (by rfl) (by decide) p81

private def e83 : MathExpr := MathExpr.binary .add e5 e82
private theorem p83 : expression tape.fetch 83 = e83 :=
  at_add tape.fetch 83 5 82 (by rfl) (by decide) p5 (by decide) p82

private def e84 : MathExpr := MathExpr.unary .inv e83
private theorem p84 : expression tape.fetch 84 = e84 :=
  at_inv tape.fetch 84 83 0 (by rfl) (by decide) p83

private def e85 : MathExpr := MathExpr.binary .mul e78 e84
private theorem p85 : expression tape.fetch 85 = e85 :=
  at_mul tape.fetch 85 78 84 (by rfl) (by decide) p78 (by decide) p84

private def e86 : MathExpr := MathExpr.binary .add e26 e70
private theorem p86 : expression tape.fetch 86 = e86 :=
  at_add tape.fetch 86 26 70 (by rfl) (by decide) p26 (by decide) p70

private def e87 : MathExpr := MathExpr.unary .inv e64
private theorem p87 : expression tape.fetch 87 = e87 :=
  at_inv tape.fetch 87 64 0 (by rfl) (by decide) p64

private def e88 : MathExpr := MathExpr.binary .mul e5 e87
private theorem p88 : expression tape.fetch 88 = e88 :=
  at_mul tape.fetch 88 5 87 (by rfl) (by decide) p5 (by decide) p87

private def e89 : MathExpr := MathExpr.binary .max e86 e88
private theorem p89 : expression tape.fetch 89 = e89 :=
  at_max tape.fetch 89 86 88 (by rfl) (by decide) p86 (by decide) p88

private def e90 : MathExpr := MathExpr.binary .add e89 e45
private theorem p90 : expression tape.fetch 90 = e90 :=
  at_add tape.fetch 90 89 45 (by rfl) (by decide) p89 (by decide) p45

private def e91 : MathExpr := MathExpr.binary .mul e44 e90
private theorem p91 : expression tape.fetch 91 = e91 :=
  at_mul tape.fetch 91 44 90 (by rfl) (by decide) p44 (by decide) p90

private def e92 : MathExpr := MathExpr.binary .add e89 e49
private theorem p92 : expression tape.fetch 92 = e92 :=
  at_add tape.fetch 92 89 49 (by rfl) (by decide) p89 (by decide) p49

private def e93 : MathExpr := MathExpr.binary .mul e48 e92
private theorem p93 : expression tape.fetch 93 = e93 :=
  at_mul tape.fetch 93 48 92 (by rfl) (by decide) p48 (by decide) p92

private def e94 : MathExpr := MathExpr.binary .mul e93 e93
private theorem p94 : expression tape.fetch 94 = e94 :=
  at_mul tape.fetch 94 93 93 (by rfl) (by decide) p93 (by decide) p93

private def e95 : MathExpr := MathExpr.binary .mul e94 e94
private theorem p95 : expression tape.fetch 95 = e95 :=
  at_mul tape.fetch 95 94 94 (by rfl) (by decide) p94 (by decide) p94

private def e96 : MathExpr := MathExpr.binary .mul e95 e93
private theorem p96 : expression tape.fetch 96 = e96 :=
  at_mul tape.fetch 96 95 93 (by rfl) (by decide) p95 (by decide) p93

private def e97 : MathExpr := MathExpr.binary .mul e96 e96
private theorem p97 : expression tape.fetch 97 = e97 :=
  at_mul tape.fetch 97 96 96 (by rfl) (by decide) p96 (by decide) p96

private def e98 : MathExpr := MathExpr.binary .mul e91 e97
private theorem p98 : expression tape.fetch 98 = e98 :=
  at_mul tape.fetch 98 91 97 (by rfl) (by decide) p91 (by decide) p97

private def e99 : MathExpr := MathExpr.binary .mul e98 e58
private theorem p99 : expression tape.fetch 99 = e99 :=
  at_mul tape.fetch 99 98 58 (by rfl) (by decide) p98 (by decide) p58

private def e100 : MathExpr := MathExpr.unary .log e99
private theorem p100 : expression tape.fetch 100 = e100 :=
  at_log tape.fetch 100 99 0 (by rfl) (by decide) p99

private def e101 : MathExpr := MathExpr.binary .mul e49 e69
private theorem p101 : expression tape.fetch 101 = e101 :=
  at_mul tape.fetch 101 49 69 (by rfl) (by decide) p49 (by decide) p69

private def e102 : MathExpr := MathExpr.unary .inv e89
private theorem p102 : expression tape.fetch 102 = e102 :=
  at_inv tape.fetch 102 89 0 (by rfl) (by decide) p89

private def e103 : MathExpr := MathExpr.binary .mul e101 e102
private theorem p103 : expression tape.fetch 103 = e103 :=
  at_mul tape.fetch 103 101 102 (by rfl) (by decide) p101 (by decide) p102

private def e104 : MathExpr := MathExpr.binary .mul e103 e81
private theorem p104 : expression tape.fetch 104 = e104 :=
  at_mul tape.fetch 104 103 81 (by rfl) (by decide) p103 (by decide) p81

private def e105 : MathExpr := MathExpr.binary .mul e104 e84
private theorem p105 : expression tape.fetch 105 = e105 :=
  at_mul tape.fetch 105 104 84 (by rfl) (by decide) p104 (by decide) p84

private def e106 : MathExpr := MathExpr.binary .add e100 e105
private theorem p106 : expression tape.fetch 106 = e106 :=
  at_add tape.fetch 106 100 105 (by rfl) (by decide) p100 (by decide) p105

private def e107 : MathExpr := MathExpr.binary .mul e85 e106
private theorem p107 : expression tape.fetch 107 = e107 :=
  at_mul tape.fetch 107 85 106 (by rfl) (by decide) p85 (by decide) p106

private def e108 : MathExpr := MathExpr.binary .add e61 e107
private theorem p108 : expression tape.fetch 108 = e108 :=
  at_add tape.fetch 108 61 107 (by rfl) (by decide) p61 (by decide) p107

private def e109 : MathExpr := MathExpr.binary .mul e2 e8
private theorem p109 : expression tape.fetch 109 = e109 :=
  at_mul tape.fetch 109 2 8 (by rfl) (by decide) p2 (by decide) p8

private def e110 : MathExpr := MathExpr.varRef 7
private theorem p110 : expression tape.fetch 110 = e110 :=
  at_input tape.fetch 110 0 0 7 (by rfl)

private def e111 : MathExpr := MathExpr.binary .mul e3 e110
private theorem p111 : expression tape.fetch 111 = e111 :=
  at_mul tape.fetch 111 3 110 (by rfl) (by decide) p3 (by decide) p110

private def e112 : MathExpr := MathExpr.unary .atan e111
private theorem p112 : expression tape.fetch 112 = e112 :=
  at_atan tape.fetch 112 111 0 (by rfl) (by decide) p111

private def e113 : MathExpr := MathExpr.binary .add e109 e112
private theorem p113 : expression tape.fetch 113 = e113 :=
  at_add tape.fetch 113 109 112 (by rfl) (by decide) p109 (by decide) p112

private def e114 : MathExpr := MathExpr.binary .mul e113 e26
private theorem p114 : expression tape.fetch 114 = e114 :=
  at_mul tape.fetch 114 113 26 (by rfl) (by decide) p113 (by decide) p26

private def e115 : MathExpr := MathExpr.unary .neg e114
private theorem p115 : expression tape.fetch 115 = e115 :=
  at_neg tape.fetch 115 114 0 (by rfl) (by decide) p114

private def e116 : MathExpr := MathExpr.unary .exp e115
private theorem p116 : expression tape.fetch 116 = e116 :=
  at_exp tape.fetch 116 115 0 (by rfl) (by decide) p115

private def e117 : MathExpr := MathExpr.binary .mul e4 e116
private theorem p117 : expression tape.fetch 117 = e117 :=
  at_mul tape.fetch 117 4 116 (by rfl) (by decide) p4 (by decide) p116

private def e118 : MathExpr := MathExpr.binary .mul e117 e77
private theorem p118 : expression tape.fetch 118 = e118 :=
  at_mul tape.fetch 118 117 77 (by rfl) (by decide) p117 (by decide) p77

private def e119 : MathExpr := MathExpr.binary .mul e113 e69
private theorem p119 : expression tape.fetch 119 = e119 :=
  at_mul tape.fetch 119 113 69 (by rfl) (by decide) p113 (by decide) p69

private def e120 : MathExpr := MathExpr.unary .neg e119
private theorem p120 : expression tape.fetch 120 = e120 :=
  at_neg tape.fetch 120 119 0 (by rfl) (by decide) p119

private def e121 : MathExpr := MathExpr.unary .exp e120
private theorem p121 : expression tape.fetch 121 = e121 :=
  at_exp tape.fetch 121 120 0 (by rfl) (by decide) p120

private def e122 : MathExpr := MathExpr.unary .neg e121
private theorem p122 : expression tape.fetch 122 = e122 :=
  at_neg tape.fetch 122 121 0 (by rfl) (by decide) p121

private def e123 : MathExpr := MathExpr.binary .add e5 e122
private theorem p123 : expression tape.fetch 123 = e123 :=
  at_add tape.fetch 123 5 122 (by rfl) (by decide) p5 (by decide) p122

private def e124 : MathExpr := MathExpr.unary .inv e123
private theorem p124 : expression tape.fetch 124 = e124 :=
  at_inv tape.fetch 124 123 0 (by rfl) (by decide) p123

private def e125 : MathExpr := MathExpr.binary .mul e118 e124
private theorem p125 : expression tape.fetch 125 = e125 :=
  at_mul tape.fetch 125 118 124 (by rfl) (by decide) p118 (by decide) p124

private def e126 : MathExpr := MathExpr.unary .inv e113
private theorem p126 : expression tape.fetch 126 = e126 :=
  at_inv tape.fetch 126 113 0 (by rfl) (by decide) p113

private def e127 : MathExpr := MathExpr.binary .mul e5 e126
private theorem p127 : expression tape.fetch 127 = e127 :=
  at_mul tape.fetch 127 5 126 (by rfl) (by decide) p5 (by decide) p126

private def e128 : MathExpr := MathExpr.binary .max e86 e127
private theorem p128 : expression tape.fetch 128 = e128 :=
  at_max tape.fetch 128 86 127 (by rfl) (by decide) p86 (by decide) p127

private def e129 : MathExpr := MathExpr.binary .add e128 e45
private theorem p129 : expression tape.fetch 129 = e129 :=
  at_add tape.fetch 129 128 45 (by rfl) (by decide) p128 (by decide) p45

private def e130 : MathExpr := MathExpr.binary .mul e44 e129
private theorem p130 : expression tape.fetch 130 = e130 :=
  at_mul tape.fetch 130 44 129 (by rfl) (by decide) p44 (by decide) p129

private def e131 : MathExpr := MathExpr.binary .add e128 e49
private theorem p131 : expression tape.fetch 131 = e131 :=
  at_add tape.fetch 131 128 49 (by rfl) (by decide) p128 (by decide) p49

private def e132 : MathExpr := MathExpr.binary .mul e48 e131
private theorem p132 : expression tape.fetch 132 = e132 :=
  at_mul tape.fetch 132 48 131 (by rfl) (by decide) p48 (by decide) p131

private def e133 : MathExpr := MathExpr.binary .mul e132 e132
private theorem p133 : expression tape.fetch 133 = e133 :=
  at_mul tape.fetch 133 132 132 (by rfl) (by decide) p132 (by decide) p132

private def e134 : MathExpr := MathExpr.binary .mul e133 e133
private theorem p134 : expression tape.fetch 134 = e134 :=
  at_mul tape.fetch 134 133 133 (by rfl) (by decide) p133 (by decide) p133

private def e135 : MathExpr := MathExpr.binary .mul e134 e132
private theorem p135 : expression tape.fetch 135 = e135 :=
  at_mul tape.fetch 135 134 132 (by rfl) (by decide) p134 (by decide) p132

private def e136 : MathExpr := MathExpr.binary .mul e135 e135
private theorem p136 : expression tape.fetch 136 = e136 :=
  at_mul tape.fetch 136 135 135 (by rfl) (by decide) p135 (by decide) p135

private def e137 : MathExpr := MathExpr.binary .mul e130 e136
private theorem p137 : expression tape.fetch 137 = e137 :=
  at_mul tape.fetch 137 130 136 (by rfl) (by decide) p130 (by decide) p136

private def e138 : MathExpr := MathExpr.binary .mul e137 e58
private theorem p138 : expression tape.fetch 138 = e138 :=
  at_mul tape.fetch 138 137 58 (by rfl) (by decide) p137 (by decide) p58

private def e139 : MathExpr := MathExpr.unary .log e138
private theorem p139 : expression tape.fetch 139 = e139 :=
  at_log tape.fetch 139 138 0 (by rfl) (by decide) p138

private def e140 : MathExpr := MathExpr.unary .inv e128
private theorem p140 : expression tape.fetch 140 = e140 :=
  at_inv tape.fetch 140 128 0 (by rfl) (by decide) p128

private def e141 : MathExpr := MathExpr.binary .mul e101 e140
private theorem p141 : expression tape.fetch 141 = e141 :=
  at_mul tape.fetch 141 101 140 (by rfl) (by decide) p101 (by decide) p140

private def e142 : MathExpr := MathExpr.binary .mul e141 e121
private theorem p142 : expression tape.fetch 142 = e142 :=
  at_mul tape.fetch 142 141 121 (by rfl) (by decide) p141 (by decide) p121

private def e143 : MathExpr := MathExpr.binary .mul e142 e124
private theorem p143 : expression tape.fetch 143 = e143 :=
  at_mul tape.fetch 143 142 124 (by rfl) (by decide) p142 (by decide) p124

private def e144 : MathExpr := MathExpr.binary .add e139 e143
private theorem p144 : expression tape.fetch 144 = e144 :=
  at_add tape.fetch 144 139 143 (by rfl) (by decide) p139 (by decide) p143

private def e145 : MathExpr := MathExpr.binary .mul e125 e144
private theorem p145 : expression tape.fetch 145 = e145 :=
  at_mul tape.fetch 145 125 144 (by rfl) (by decide) p125 (by decide) p144

private def e146 : MathExpr := MathExpr.binary .add e108 e145
private theorem p146 : expression tape.fetch 146 = e146 :=
  at_add tape.fetch 146 108 145 (by rfl) (by decide) p108 (by decide) p145

private def e147 : MathExpr := MathExpr.binary .mul e111 e111
private theorem p147 : expression tape.fetch 147 = e147 :=
  at_mul tape.fetch 147 111 111 (by rfl) (by decide) p111 (by decide) p111

private def e148 : MathExpr := MathExpr.binary .add e5 e147
private theorem p148 : expression tape.fetch 148 = e148 :=
  at_add tape.fetch 148 5 147 (by rfl) (by decide) p5 (by decide) p147

private def e149 : MathExpr := MathExpr.unary .sqrt e148
private theorem p149 : expression tape.fetch 149 = e149 :=
  at_sqrt tape.fetch 149 148 0 (by rfl) (by decide) p148

private def e150 : MathExpr := MathExpr.unary .sqrt e149
private theorem p150 : expression tape.fetch 150 = e150 :=
  at_sqrt tape.fetch 150 149 0 (by rfl) (by decide) p149

private def e151 : MathExpr := MathExpr.unary .inv e150
private theorem p151 : expression tape.fetch 151 = e151 :=
  at_inv tape.fetch 151 150 0 (by rfl) (by decide) p150

private def e152 : MathExpr := MathExpr.binary .mul e146 e151
private theorem p152 : expression tape.fetch 152 = e152 :=
  at_mul tape.fetch 152 146 151 (by rfl) (by decide) p146 (by decide) p151

private def e153 : MathExpr := MathExpr.varRef 0
private theorem p153 : expression tape.fetch 153 = e153 :=
  at_input tape.fetch 153 0 0 0 (by rfl)

private def e154 : MathExpr := MathExpr.varRef 1
private theorem p154 : expression tape.fetch 154 = e154 :=
  at_input tape.fetch 154 0 0 1 (by rfl)

private def e155 : MathExpr := MathExpr.varRef 2
private theorem p155 : expression tape.fetch 155 = e155 :=
  at_input tape.fetch 155 0 0 2 (by rfl)

private def e156 : MathExpr := MathExpr.varRef 3
private theorem p156 : expression tape.fetch 156 = e156 :=
  at_input tape.fetch 156 0 0 3 (by rfl)

private def e157 : MathExpr := MathExpr.binary .mul e153 e153
private theorem p157 : expression tape.fetch 157 = e157 :=
  at_mul tape.fetch 157 153 153 (by rfl) (by decide) p153 (by decide) p153

private def e158 : MathExpr := MathExpr.binary .mul e157 e153
private theorem p158 : expression tape.fetch 158 = e158 :=
  at_mul tape.fetch 158 157 153 (by rfl) (by decide) p157 (by decide) p153

private def e159 : MathExpr := MathExpr.binary .mul e155 e158
private theorem p159 : expression tape.fetch 159 = e159 :=
  at_mul tape.fetch 159 155 158 (by rfl) (by decide) p155 (by decide) p158

private def e160 : MathExpr := MathExpr.unary .sqrt e37
private theorem p160 : expression tape.fetch 160 = e160 :=
  at_sqrt tape.fetch 160 37 0 (by rfl) (by decide) p37

private def e161 : MathExpr := MathExpr.binary .mul e160 e153
private theorem p161 : expression tape.fetch 161 = e161 :=
  at_mul tape.fetch 161 160 153 (by rfl) (by decide) p160 (by decide) p153

private def e162 : MathExpr := MathExpr.binary .min e159 e161
private theorem p162 : expression tape.fetch 162 = e162 :=
  at_min tape.fetch 162 159 161 (by rfl) (by decide) p159 (by decide) p161

private def e163 : MathExpr := MathExpr.binary .mul e153 e8
private theorem p163 : expression tape.fetch 163 = e163 :=
  at_mul tape.fetch 163 153 8 (by rfl) (by decide) p153 (by decide) p8

private def e164 : MathExpr := MathExpr.unary .exp e163
private theorem p164 : expression tape.fetch 164 = e164 :=
  at_exp tape.fetch 164 163 0 (by rfl) (by decide) p163

private def e165 : MathExpr := MathExpr.unary .inv e164
private theorem p165 : expression tape.fetch 165 = e165 :=
  at_inv tape.fetch 165 164 0 (by rfl) (by decide) p164

private def e166 : MathExpr := MathExpr.binary .mul e162 e165
private theorem p166 : expression tape.fetch 166 = e166 :=
  at_mul tape.fetch 166 162 165 (by rfl) (by decide) p162 (by decide) p165

private def e167 : MathExpr := MathExpr.binary .mul e155 e153
private theorem p167 : expression tape.fetch 167 = e167 :=
  at_mul tape.fetch 167 155 153 (by rfl) (by decide) p155 (by decide) p153

private def e168 : MathExpr := MathExpr.unary .sqrt e110
private theorem p168 : expression tape.fetch 168 = e168 :=
  at_sqrt tape.fetch 168 110 0 (by rfl) (by decide) p110

private def e169 : MathExpr := MathExpr.binary .mul e167 e168
private theorem p169 : expression tape.fetch 169 = e169 :=
  at_mul tape.fetch 169 167 168 (by rfl) (by decide) p167 (by decide) p168

private def e170 : MathExpr := MathExpr.unary .inv e169
private theorem p170 : expression tape.fetch 170 = e170 :=
  at_inv tape.fetch 170 169 0 (by rfl) (by decide) p169

private def e171 : MathExpr := MathExpr.binary .mul e5 e170
private theorem p171 : expression tape.fetch 171 = e171 :=
  at_mul tape.fetch 171 5 170 (by rfl) (by decide) p5 (by decide) p170

private def e172 : MathExpr := MathExpr.binary .min e166 e171
private theorem p172 : expression tape.fetch 172 = e172 :=
  at_min tape.fetch 172 166 171 (by rfl) (by decide) p166 (by decide) p171

private def e173 : MathExpr := MathExpr.rational ((12 : ℚ) / (125 : ℚ))
private theorem p173 : expression tape.fetch 173 = e173 :=
  (at_literal tape.fetch 173 0 0 (876900982398541750922210899629769811793559525785600000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (876900982398541750922210899629769811793559525785600000000000000000 : Int) (12 : Int) (125 : Int) (by decide) (by decide)))

private def e174 : MathExpr := MathExpr.unary .inv e156
private theorem p174 : expression tape.fetch 174 = e174 :=
  at_inv tape.fetch 174 156 0 (by rfl) (by decide) p156

private def e175 : MathExpr := MathExpr.binary .mul e1 e174
private theorem p175 : expression tape.fetch 175 = e175 :=
  at_mul tape.fetch 175 1 174 (by rfl) (by decide) p1 (by decide) p174

private def e176 : MathExpr := MathExpr.unary .sqrt e175
private theorem p176 : expression tape.fetch 176 = e176 :=
  at_sqrt tape.fetch 176 175 0 (by rfl) (by decide) p175

private def e177 : MathExpr := MathExpr.binary .mul e154 e176
private theorem p177 : expression tape.fetch 177 = e177 :=
  at_mul tape.fetch 177 154 176 (by rfl) (by decide) p154 (by decide) p176

private def e178 : MathExpr := MathExpr.unary .inv e149
private theorem p178 : expression tape.fetch 178 = e178 :=
  at_inv tape.fetch 178 149 0 (by rfl) (by decide) p149

private def e179 : MathExpr := MathExpr.binary .mul e177 e178
private theorem p179 : expression tape.fetch 179 = e179 :=
  at_mul tape.fetch 179 177 178 (by rfl) (by decide) p177 (by decide) p178

private def e180 : MathExpr := MathExpr.binary .min e173 e179
private theorem p180 : expression tape.fetch 180 = e180 :=
  at_min tape.fetch 180 173 179 (by rfl) (by decide) p173 (by decide) p179

private def e181 : MathExpr := MathExpr.rational ((3 : ℚ) / (1000 : ℚ))
private theorem p181 : expression tape.fetch 181 = e181 :=
  (at_literal tape.fetch 181 0 0 (27403155699954429716319090613430306618548735180800000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (27403155699954429716319090613430306618548735180800000000000000000 : Int) (3 : Int) (1000 : Int) (by decide) (by decide)))

private def e182 : MathExpr := MathExpr.binary .add e180 e181
private theorem p182 : expression tape.fetch 182 = e182 :=
  at_add tape.fetch 182 180 181 (by rfl) (by decide) p180 (by decide) p181

private def e183 : MathExpr := MathExpr.binary .mul e172 e152
private theorem p183 : expression tape.fetch 183 = e183 :=
  at_mul tape.fetch 183 172 152 (by rfl) (by decide) p172 (by decide) p152

private def e184 : MathExpr := MathExpr.binary .add e182 e183
private theorem p184 : expression tape.fetch 184 = e184 :=
  at_add tape.fetch 184 182 183 (by rfl) (by decide) p182 (by decide) p183

theorem formula : expression tape.fetch 184 = profilePriceExpr 1 false := by
  refine p184.trans ?_
  certify_profile_formula
#print axioms formula
end ProfileTape1positive
