module

public import ProfileTape2positive
public import ScaledBinding
public import ProfileFormula

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape2positive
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

private def e21 : MathExpr := MathExpr.varRef 7
private theorem p21 : expression tape.fetch 21 = e21 :=
  at_input tape.fetch 21 0 0 7 (by rfl)

private def e22 : MathExpr := MathExpr.binary .mul e3 e21
private theorem p22 : expression tape.fetch 22 = e22 :=
  at_mul tape.fetch 22 3 21 (by rfl) (by decide) p3 (by decide) p21

private def e23 : MathExpr := MathExpr.unary .inv e22
private theorem p23 : expression tape.fetch 23 = e23 :=
  at_inv tape.fetch 23 22 0 (by rfl) (by decide) p22

private def e24 : MathExpr := MathExpr.binary .mul e5 e23
private theorem p24 : expression tape.fetch 24 = e24 :=
  at_mul tape.fetch 24 5 23 (by rfl) (by decide) p5 (by decide) p23

private def e25 : MathExpr := MathExpr.unary .atan e24
private theorem p25 : expression tape.fetch 25 = e25 :=
  at_atan tape.fetch 25 24 0 (by rfl) (by decide) p24

private def e26 : MathExpr := MathExpr.binary .mul e25 e16
private theorem p26 : expression tape.fetch 26 = e26 :=
  at_mul tape.fetch 26 25 16 (by rfl) (by decide) p25 (by decide) p16

private def e27 : MathExpr := MathExpr.unary .neg e26
private theorem p27 : expression tape.fetch 27 = e27 :=
  at_neg tape.fetch 27 26 0 (by rfl) (by decide) p26

private def e28 : MathExpr := MathExpr.unary .exp e27
private theorem p28 : expression tape.fetch 28 = e28 :=
  at_exp tape.fetch 28 27 0 (by rfl) (by decide) p27

private def e29 : MathExpr := MathExpr.binary .mul e4 e28
private theorem p29 : expression tape.fetch 29 = e29 :=
  at_mul tape.fetch 29 4 28 (by rfl) (by decide) p4 (by decide) p28

private def e30 : MathExpr := MathExpr.binary .mul e2 e16
private theorem p30 : expression tape.fetch 30 = e30 :=
  at_mul tape.fetch 30 2 16 (by rfl) (by decide) p2 (by decide) p16

private def e31 : MathExpr := MathExpr.unary .exp e30
private theorem p31 : expression tape.fetch 31 = e31 :=
  at_exp tape.fetch 31 30 0 (by rfl) (by decide) p30

private def e32 : MathExpr := MathExpr.unary .inv e31
private theorem p32 : expression tape.fetch 32 = e32 :=
  at_inv tape.fetch 32 31 0 (by rfl) (by decide) p31

private def e33 : MathExpr := MathExpr.binary .add e31 e32
private theorem p33 : expression tape.fetch 33 = e33 :=
  at_add tape.fetch 33 31 32 (by rfl) (by decide) p31 (by decide) p32

private def e34 : MathExpr := MathExpr.binary .mul e33 e8
private theorem p34 : expression tape.fetch 34 = e34 :=
  at_mul tape.fetch 34 33 8 (by rfl) (by decide) p33 (by decide) p8

private def e35 : MathExpr := MathExpr.unary .inv e34
private theorem p35 : expression tape.fetch 35 = e35 :=
  at_inv tape.fetch 35 34 0 (by rfl) (by decide) p34

private def e36 : MathExpr := MathExpr.binary .mul e2 e35
private theorem p36 : expression tape.fetch 36 = e36 :=
  at_mul tape.fetch 36 2 35 (by rfl) (by decide) p2 (by decide) p35

private def e37 : MathExpr := MathExpr.unary .sqrt e36
private theorem p37 : expression tape.fetch 37 = e37 :=
  at_sqrt tape.fetch 37 36 0 (by rfl) (by decide) p36

private def e38 : MathExpr := MathExpr.unary .atan e22
private theorem p38 : expression tape.fetch 38 = e38 :=
  at_atan tape.fetch 38 22 0 (by rfl) (by decide) p22

private def e39 : MathExpr := MathExpr.binary .mul e38 e16
private theorem p39 : expression tape.fetch 39 = e39 :=
  at_mul tape.fetch 39 38 16 (by rfl) (by decide) p38 (by decide) p16

private def e40 : MathExpr := MathExpr.unary .exp e39
private theorem p40 : expression tape.fetch 40 = e40 :=
  at_exp tape.fetch 40 39 0 (by rfl) (by decide) p39

private def e41 : MathExpr := MathExpr.binary .mul e40 e40
private theorem p41 : expression tape.fetch 41 = e41 :=
  at_mul tape.fetch 41 40 40 (by rfl) (by decide) p40 (by decide) p40

private def e42 : MathExpr := MathExpr.binary .mul e37 e41
private theorem p42 : expression tape.fetch 42 = e42 :=
  at_mul tape.fetch 42 37 41 (by rfl) (by decide) p37 (by decide) p41

private def e43 : MathExpr := MathExpr.binary .min e29 e42
private theorem p43 : expression tape.fetch 43 = e43 :=
  at_min tape.fetch 43 29 42 (by rfl) (by decide) p29 (by decide) p42

private def e44 : MathExpr := MathExpr.unary .neg e43
private theorem p44 : expression tape.fetch 44 = e44 :=
  at_neg tape.fetch 44 43 0 (by rfl) (by decide) p43

private def e45 : MathExpr := MathExpr.binary .add e20 e44
private theorem p45 : expression tape.fetch 45 = e45 :=
  at_add tape.fetch 45 20 44 (by rfl) (by decide) p20 (by decide) p44

private def e46 : MathExpr := MathExpr.binary .max e45 e0
private theorem p46 : expression tape.fetch 46 = e46 :=
  at_max tape.fetch 46 45 0 (by rfl) (by decide) p45 (by decide) p0

private def e47 : MathExpr := MathExpr.rational ((10 : ℚ) / (1 : ℚ))
private theorem p47 : expression tape.fetch 47 = e47 :=
  (at_literal tape.fetch 47 0 0 (91343852333181432387730302044767688728495783936000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (91343852333181432387730302044767688728495783936000000000000000000000 : Int) (10 : Int) (1 : Int) (by decide) (by decide)))

private def e48 : MathExpr := MathExpr.rational ((9 : ℚ) / (4 : ℚ))
private theorem p48 : expression tape.fetch 48 = e48 :=
  (at_literal tape.fetch 48 0 0 (20552366774965822287239317960072729963911551385600000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (20552366774965822287239317960072729963911551385600000000000000000000 : Int) (9 : Int) (4 : Int) (by decide) (by decide)))

private def e49 : MathExpr := MathExpr.binary .mul e5 e16
private theorem p49 : expression tape.fetch 49 = e49 :=
  at_mul tape.fetch 49 5 16 (by rfl) (by decide) p5 (by decide) p16

private def e50 : MathExpr := MathExpr.binary .mul e49 e49
private theorem p50 : expression tape.fetch 50 = e50 :=
  at_mul tape.fetch 50 49 49 (by rfl) (by decide) p49 (by decide) p49

private def e51 : MathExpr := MathExpr.binary .add e48 e50
private theorem p51 : expression tape.fetch 51 = e51 :=
  at_add tape.fetch 51 48 50 (by rfl) (by decide) p48 (by decide) p50

private def e52 : MathExpr := MathExpr.unary .sqrt e51
private theorem p52 : expression tape.fetch 52 = e52 :=
  at_sqrt tape.fetch 52 51 0 (by rfl) (by decide) p51

private def e53 : MathExpr := MathExpr.unary .inv e52
private theorem p53 : expression tape.fetch 53 = e53 :=
  at_inv tape.fetch 53 52 0 (by rfl) (by decide) p52

private def e54 : MathExpr := MathExpr.binary .mul e47 e53
private theorem p54 : expression tape.fetch 54 = e54 :=
  at_mul tape.fetch 54 47 53 (by rfl) (by decide) p47 (by decide) p53

private def e55 : MathExpr := MathExpr.unary .log e54
private theorem p55 : expression tape.fetch 55 = e55 :=
  at_log tape.fetch 55 54 0 (by rfl) (by decide) p54

private def e56 : MathExpr := MathExpr.unary .inv e55
private theorem p56 : expression tape.fetch 56 = e56 :=
  at_inv tape.fetch 56 55 0 (by rfl) (by decide) p55

private def e57 : MathExpr := MathExpr.binary .mul e46 e56
private theorem p57 : expression tape.fetch 57 = e57 :=
  at_mul tape.fetch 57 46 56 (by rfl) (by decide) p46 (by decide) p56

private def e58 : MathExpr := MathExpr.binary .add e0 e57
private theorem p58 : expression tape.fetch 58 = e58 :=
  at_add tape.fetch 58 0 57 (by rfl) (by decide) p0 (by decide) p57

private def e59 : MathExpr := MathExpr.unary .inv e14
private theorem p59 : expression tape.fetch 59 = e59 :=
  at_inv tape.fetch 59 14 0 (by rfl) (by decide) p14

private def e60 : MathExpr := MathExpr.binary .mul e5 e59
private theorem p60 : expression tape.fetch 60 = e60 :=
  at_mul tape.fetch 60 5 59 (by rfl) (by decide) p5 (by decide) p59

private def e61 : MathExpr := MathExpr.unary .atan e60
private theorem p61 : expression tape.fetch 61 = e61 :=
  at_atan tape.fetch 61 60 0 (by rfl) (by decide) p60

private def e62 : MathExpr := MathExpr.binary .mul e61 e16
private theorem p62 : expression tape.fetch 62 = e62 :=
  at_mul tape.fetch 62 61 16 (by rfl) (by decide) p61 (by decide) p16

private def e63 : MathExpr := MathExpr.unary .neg e62
private theorem p63 : expression tape.fetch 63 = e63 :=
  at_neg tape.fetch 63 62 0 (by rfl) (by decide) p62

private def e64 : MathExpr := MathExpr.unary .exp e63
private theorem p64 : expression tape.fetch 64 = e64 :=
  at_exp tape.fetch 64 63 0 (by rfl) (by decide) p63

private def e65 : MathExpr := MathExpr.binary .mul e4 e64
private theorem p65 : expression tape.fetch 65 = e65 :=
  at_mul tape.fetch 65 4 64 (by rfl) (by decide) p4 (by decide) p64

private def e66 : MathExpr := MathExpr.binary .mul e18 e18
private theorem p66 : expression tape.fetch 66 = e66 :=
  at_mul tape.fetch 66 18 18 (by rfl) (by decide) p18 (by decide) p18

private def e67 : MathExpr := MathExpr.binary .mul e37 e66
private theorem p67 : expression tape.fetch 67 = e67 :=
  at_mul tape.fetch 67 37 66 (by rfl) (by decide) p37 (by decide) p66

private def e68 : MathExpr := MathExpr.binary .min e65 e67
private theorem p68 : expression tape.fetch 68 = e68 :=
  at_min tape.fetch 68 65 67 (by rfl) (by decide) p65 (by decide) p67

private def e69 : MathExpr := MathExpr.unary .neg e0
private theorem p69 : expression tape.fetch 69 = e69 :=
  at_neg tape.fetch 69 0 0 (by rfl) (by decide) p0

private def e70 : MathExpr := MathExpr.binary .add e68 e69
private theorem p70 : expression tape.fetch 70 = e70 :=
  at_add tape.fetch 70 68 69 (by rfl) (by decide) p68 (by decide) p69

private def e71 : MathExpr := MathExpr.binary .max e70 e0
private theorem p71 : expression tape.fetch 71 = e71 :=
  at_max tape.fetch 71 70 0 (by rfl) (by decide) p70 (by decide) p0

private def e72 : MathExpr := MathExpr.binary .mul e1 e16
private theorem p72 : expression tape.fetch 72 = e72 :=
  at_mul tape.fetch 72 1 16 (by rfl) (by decide) p1 (by decide) p16

private def e73 : MathExpr := MathExpr.binary .mul e72 e72
private theorem p73 : expression tape.fetch 73 = e73 :=
  at_mul tape.fetch 73 72 72 (by rfl) (by decide) p72 (by decide) p72

private def e74 : MathExpr := MathExpr.binary .add e48 e73
private theorem p74 : expression tape.fetch 74 = e74 :=
  at_add tape.fetch 74 48 73 (by rfl) (by decide) p48 (by decide) p73

private def e75 : MathExpr := MathExpr.unary .sqrt e74
private theorem p75 : expression tape.fetch 75 = e75 :=
  at_sqrt tape.fetch 75 74 0 (by rfl) (by decide) p74

private def e76 : MathExpr := MathExpr.unary .inv e75
private theorem p76 : expression tape.fetch 76 = e76 :=
  at_inv tape.fetch 76 75 0 (by rfl) (by decide) p75

private def e77 : MathExpr := MathExpr.binary .mul e47 e76
private theorem p77 : expression tape.fetch 77 = e77 :=
  at_mul tape.fetch 77 47 76 (by rfl) (by decide) p47 (by decide) p76

private def e78 : MathExpr := MathExpr.unary .log e77
private theorem p78 : expression tape.fetch 78 = e78 :=
  at_log tape.fetch 78 77 0 (by rfl) (by decide) p77

private def e79 : MathExpr := MathExpr.unary .inv e78
private theorem p79 : expression tape.fetch 79 = e79 :=
  at_inv tape.fetch 79 78 0 (by rfl) (by decide) p78

private def e80 : MathExpr := MathExpr.binary .mul e71 e79
private theorem p80 : expression tape.fetch 80 = e80 :=
  at_mul tape.fetch 80 71 79 (by rfl) (by decide) p71 (by decide) p79

private def e81 : MathExpr := MathExpr.binary .add e58 e80
private theorem p81 : expression tape.fetch 81 = e81 :=
  at_add tape.fetch 81 58 80 (by rfl) (by decide) p58 (by decide) p80

private def e82 : MathExpr := MathExpr.rational ((1400 : ℚ) / (1 : ℚ))
private theorem p82 : expression tape.fetch 82 = e82 :=
  (at_literal tape.fetch 82 0 0 (12788139326645400534282242286267476421989409751040000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (12788139326645400534282242286267476421989409751040000000000000000000000 : Int) (1400 : Int) (1 : Int) (by decide) (by decide)))

private def e83 : MathExpr := MathExpr.varRef 4
private theorem p83 : expression tape.fetch 83 = e83 :=
  at_input tape.fetch 83 0 0 4 (by rfl)

private def e84 : MathExpr := MathExpr.binary .mul e83 e83
private theorem p84 : expression tape.fetch 84 = e84 :=
  at_mul tape.fetch 84 83 83 (by rfl) (by decide) p83 (by decide) p83

private def e85 : MathExpr := MathExpr.binary .mul e84 e84
private theorem p85 : expression tape.fetch 85 = e85 :=
  at_mul tape.fetch 85 84 84 (by rfl) (by decide) p84 (by decide) p84

private def e86 : MathExpr := MathExpr.binary .mul e85 e85
private theorem p86 : expression tape.fetch 86 = e86 :=
  at_mul tape.fetch 86 85 85 (by rfl) (by decide) p85 (by decide) p85

private def e87 : MathExpr := MathExpr.binary .mul e86 e83
private theorem p87 : expression tape.fetch 87 = e87 :=
  at_mul tape.fetch 87 86 83 (by rfl) (by decide) p86 (by decide) p83

private def e88 : MathExpr := MathExpr.binary .mul e82 e87
private theorem p88 : expression tape.fetch 88 = e88 :=
  at_mul tape.fetch 88 82 87 (by rfl) (by decide) p82 (by decide) p87

private def e89 : MathExpr := MathExpr.binary .add e83 e5
private theorem p89 : expression tape.fetch 89 = e89 :=
  at_add tape.fetch 89 83 5 (by rfl) (by decide) p83 (by decide) p5

private def e90 : MathExpr := MathExpr.binary .mul e88 e89
private theorem p90 : expression tape.fetch 90 = e90 :=
  at_mul tape.fetch 90 88 89 (by rfl) (by decide) p88 (by decide) p89

private def e91 : MathExpr := MathExpr.rational ((22 : ℚ) / (1 : ℚ))
private theorem p91 : expression tape.fetch 91 = e91 :=
  (at_literal tape.fetch 91 0 0 (200956475132999151253006664498488915202690724659200000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (200956475132999151253006664498488915202690724659200000000000000000000 : Int) (22 : Int) (1 : Int) (by decide) (by decide)))

private def e92 : MathExpr := MathExpr.binary .add e0 e91
private theorem p92 : expression tape.fetch 92 = e92 :=
  at_add tape.fetch 92 0 91 (by rfl) (by decide) p0 (by decide) p91

private def e93 : MathExpr := MathExpr.binary .mul e90 e92
private theorem p93 : expression tape.fetch 93 = e93 :=
  at_mul tape.fetch 93 90 92 (by rfl) (by decide) p90 (by decide) p92

private def e94 : MathExpr := MathExpr.rational ((5 : ℚ) / (4 : ℚ))
private theorem p94 : expression tape.fetch 94 = e94 :=
  (at_literal tape.fetch 94 0 0 (11417981541647679048466287755595961091061972992000000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (11417981541647679048466287755595961091061972992000000000000000000000 : Int) (5 : Int) (4 : Int) (by decide) (by decide)))

private def e95 : MathExpr := MathExpr.rational ((11 : ℚ) / (1 : ℚ))
private theorem p95 : expression tape.fetch 95 = e95 :=
  (at_literal tape.fetch 95 0 0 (100478237566499575626503332249244457601345362329600000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (100478237566499575626503332249244457601345362329600000000000000000000 : Int) (11 : Int) (1 : Int) (by decide) (by decide)))

private def e96 : MathExpr := MathExpr.binary .add e0 e95
private theorem p96 : expression tape.fetch 96 = e96 :=
  at_add tape.fetch 96 0 95 (by rfl) (by decide) p0 (by decide) p95

private def e97 : MathExpr := MathExpr.binary .mul e94 e96
private theorem p97 : expression tape.fetch 97 = e97 :=
  at_mul tape.fetch 97 94 96 (by rfl) (by decide) p94 (by decide) p96

private def e98 : MathExpr := MathExpr.binary .mul e97 e97
private theorem p98 : expression tape.fetch 98 = e98 :=
  at_mul tape.fetch 98 97 97 (by rfl) (by decide) p97 (by decide) p97

private def e99 : MathExpr := MathExpr.binary .mul e98 e98
private theorem p99 : expression tape.fetch 99 = e99 :=
  at_mul tape.fetch 99 98 98 (by rfl) (by decide) p98 (by decide) p98

private def e100 : MathExpr := MathExpr.binary .mul e99 e97
private theorem p100 : expression tape.fetch 100 = e100 :=
  at_mul tape.fetch 100 99 97 (by rfl) (by decide) p99 (by decide) p97

private def e101 : MathExpr := MathExpr.binary .mul e100 e100
private theorem p101 : expression tape.fetch 101 = e101 :=
  at_mul tape.fetch 101 100 100 (by rfl) (by decide) p100 (by decide) p100

private def e102 : MathExpr := MathExpr.binary .mul e93 e101
private theorem p102 : expression tape.fetch 102 = e102 :=
  at_mul tape.fetch 102 93 101 (by rfl) (by decide) p93 (by decide) p101

private def e103 : MathExpr := MathExpr.rational ((71 : ℚ) / (200 : ℚ))
private theorem p103 : expression tape.fetch 103 = e103 :=
  (at_literal tape.fetch 103 0 0 (3242706757827940849764425722589252949861600329728000000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (3242706757827940849764425722589252949861600329728000000000000000000 : Int) (71 : Int) (200 : Int) (by decide) (by decide)))

private def e104 : MathExpr := MathExpr.unary .inv e103
private theorem p104 : expression tape.fetch 104 = e104 :=
  at_inv tape.fetch 104 103 0 (by rfl) (by decide) p103

private def e105 : MathExpr := MathExpr.binary .mul e102 e104
private theorem p105 : expression tape.fetch 105 = e105 :=
  at_mul tape.fetch 105 102 104 (by rfl) (by decide) p102 (by decide) p104

private def e106 : MathExpr := MathExpr.unary .log e105
private theorem p106 : expression tape.fetch 106 = e106 :=
  at_log tape.fetch 106 105 0 (by rfl) (by decide) p105

private def e107 : MathExpr := MathExpr.binary .mul e81 e106
private theorem p107 : expression tape.fetch 107 = e107 :=
  at_mul tape.fetch 107 81 106 (by rfl) (by decide) p81 (by decide) p106

private def e108 : MathExpr := MathExpr.binary .mul e61 e72
private theorem p108 : expression tape.fetch 108 = e108 :=
  at_mul tape.fetch 108 61 72 (by rfl) (by decide) p61 (by decide) p72

private def e109 : MathExpr := MathExpr.unary .neg e108
private theorem p109 : expression tape.fetch 109 = e109 :=
  at_neg tape.fetch 109 108 0 (by rfl) (by decide) p108

private def e110 : MathExpr := MathExpr.unary .exp e109
private theorem p110 : expression tape.fetch 110 = e110 :=
  at_exp tape.fetch 110 109 0 (by rfl) (by decide) p109

private def e111 : MathExpr := MathExpr.binary .mul e4 e110
private theorem p111 : expression tape.fetch 111 = e111 :=
  at_mul tape.fetch 111 4 110 (by rfl) (by decide) p4 (by decide) p110

private def e112 : MathExpr := MathExpr.varRef 6
private theorem p112 : expression tape.fetch 112 = e112 :=
  at_input tape.fetch 112 0 0 6 (by rfl)

private def e113 : MathExpr := MathExpr.binary .mul e112 e8
private theorem p113 : expression tape.fetch 113 = e113 :=
  at_mul tape.fetch 113 112 8 (by rfl) (by decide) p112 (by decide) p8

private def e114 : MathExpr := MathExpr.binary .mul e113 e113
private theorem p114 : expression tape.fetch 114 = e114 :=
  at_mul tape.fetch 114 113 113 (by rfl) (by decide) p113 (by decide) p113

private def e115 : MathExpr := MathExpr.binary .add e48 e114
private theorem p115 : expression tape.fetch 115 = e115 :=
  at_add tape.fetch 115 48 114 (by rfl) (by decide) p48 (by decide) p114

private def e116 : MathExpr := MathExpr.unary .sqrt e115
private theorem p116 : expression tape.fetch 116 = e116 :=
  at_sqrt tape.fetch 116 115 0 (by rfl) (by decide) p115

private def e117 : MathExpr := MathExpr.unary .inv e116
private theorem p117 : expression tape.fetch 117 = e117 :=
  at_inv tape.fetch 117 116 0 (by rfl) (by decide) p116

private def e118 : MathExpr := MathExpr.binary .mul e47 e117
private theorem p118 : expression tape.fetch 118 = e118 :=
  at_mul tape.fetch 118 47 117 (by rfl) (by decide) p47 (by decide) p117

private def e119 : MathExpr := MathExpr.unary .log e118
private theorem p119 : expression tape.fetch 119 = e119 :=
  at_log tape.fetch 119 118 0 (by rfl) (by decide) p118

private def e120 : MathExpr := MathExpr.unary .inv e119
private theorem p120 : expression tape.fetch 120 = e120 :=
  at_inv tape.fetch 120 119 0 (by rfl) (by decide) p119

private def e121 : MathExpr := MathExpr.binary .mul e111 e120
private theorem p121 : expression tape.fetch 121 = e121 :=
  at_mul tape.fetch 121 111 120 (by rfl) (by decide) p111 (by decide) p120

private def e122 : MathExpr := MathExpr.binary .mul e61 e112
private theorem p122 : expression tape.fetch 122 = e122 :=
  at_mul tape.fetch 122 61 112 (by rfl) (by decide) p61 (by decide) p112

private def e123 : MathExpr := MathExpr.unary .neg e122
private theorem p123 : expression tape.fetch 123 = e123 :=
  at_neg tape.fetch 123 122 0 (by rfl) (by decide) p122

private def e124 : MathExpr := MathExpr.unary .exp e123
private theorem p124 : expression tape.fetch 124 = e124 :=
  at_exp tape.fetch 124 123 0 (by rfl) (by decide) p123

private def e125 : MathExpr := MathExpr.unary .neg e124
private theorem p125 : expression tape.fetch 125 = e125 :=
  at_neg tape.fetch 125 124 0 (by rfl) (by decide) p124

private def e126 : MathExpr := MathExpr.binary .add e5 e125
private theorem p126 : expression tape.fetch 126 = e126 :=
  at_add tape.fetch 126 5 125 (by rfl) (by decide) p5 (by decide) p125

private def e127 : MathExpr := MathExpr.unary .inv e126
private theorem p127 : expression tape.fetch 127 = e127 :=
  at_inv tape.fetch 127 126 0 (by rfl) (by decide) p126

private def e128 : MathExpr := MathExpr.binary .mul e121 e127
private theorem p128 : expression tape.fetch 128 = e128 :=
  at_mul tape.fetch 128 121 127 (by rfl) (by decide) p121 (by decide) p127

private def e129 : MathExpr := MathExpr.binary .add e72 e113
private theorem p129 : expression tape.fetch 129 = e129 :=
  at_add tape.fetch 129 72 113 (by rfl) (by decide) p72 (by decide) p113

private def e130 : MathExpr := MathExpr.unary .inv e61
private theorem p130 : expression tape.fetch 130 = e130 :=
  at_inv tape.fetch 130 61 0 (by rfl) (by decide) p61

private def e131 : MathExpr := MathExpr.binary .mul e5 e130
private theorem p131 : expression tape.fetch 131 = e131 :=
  at_mul tape.fetch 131 5 130 (by rfl) (by decide) p5 (by decide) p130

private def e132 : MathExpr := MathExpr.binary .max e129 e131
private theorem p132 : expression tape.fetch 132 = e132 :=
  at_max tape.fetch 132 129 131 (by rfl) (by decide) p129 (by decide) p131

private def e133 : MathExpr := MathExpr.binary .add e132 e91
private theorem p133 : expression tape.fetch 133 = e133 :=
  at_add tape.fetch 133 132 91 (by rfl) (by decide) p132 (by decide) p91

private def e134 : MathExpr := MathExpr.binary .mul e90 e133
private theorem p134 : expression tape.fetch 134 = e134 :=
  at_mul tape.fetch 134 90 133 (by rfl) (by decide) p90 (by decide) p133

private def e135 : MathExpr := MathExpr.binary .add e132 e95
private theorem p135 : expression tape.fetch 135 = e135 :=
  at_add tape.fetch 135 132 95 (by rfl) (by decide) p132 (by decide) p95

private def e136 : MathExpr := MathExpr.binary .mul e94 e135
private theorem p136 : expression tape.fetch 136 = e136 :=
  at_mul tape.fetch 136 94 135 (by rfl) (by decide) p94 (by decide) p135

private def e137 : MathExpr := MathExpr.binary .mul e136 e136
private theorem p137 : expression tape.fetch 137 = e137 :=
  at_mul tape.fetch 137 136 136 (by rfl) (by decide) p136 (by decide) p136

private def e138 : MathExpr := MathExpr.binary .mul e137 e137
private theorem p138 : expression tape.fetch 138 = e138 :=
  at_mul tape.fetch 138 137 137 (by rfl) (by decide) p137 (by decide) p137

private def e139 : MathExpr := MathExpr.binary .mul e138 e136
private theorem p139 : expression tape.fetch 139 = e139 :=
  at_mul tape.fetch 139 138 136 (by rfl) (by decide) p138 (by decide) p136

private def e140 : MathExpr := MathExpr.binary .mul e139 e139
private theorem p140 : expression tape.fetch 140 = e140 :=
  at_mul tape.fetch 140 139 139 (by rfl) (by decide) p139 (by decide) p139

private def e141 : MathExpr := MathExpr.binary .mul e134 e140
private theorem p141 : expression tape.fetch 141 = e141 :=
  at_mul tape.fetch 141 134 140 (by rfl) (by decide) p134 (by decide) p140

private def e142 : MathExpr := MathExpr.binary .mul e141 e104
private theorem p142 : expression tape.fetch 142 = e142 :=
  at_mul tape.fetch 142 141 104 (by rfl) (by decide) p141 (by decide) p104

private def e143 : MathExpr := MathExpr.unary .log e142
private theorem p143 : expression tape.fetch 143 = e143 :=
  at_log tape.fetch 143 142 0 (by rfl) (by decide) p142

private def e144 : MathExpr := MathExpr.binary .mul e95 e112
private theorem p144 : expression tape.fetch 144 = e144 :=
  at_mul tape.fetch 144 95 112 (by rfl) (by decide) p95 (by decide) p112

private def e145 : MathExpr := MathExpr.unary .inv e132
private theorem p145 : expression tape.fetch 145 = e145 :=
  at_inv tape.fetch 145 132 0 (by rfl) (by decide) p132

private def e146 : MathExpr := MathExpr.binary .mul e144 e145
private theorem p146 : expression tape.fetch 146 = e146 :=
  at_mul tape.fetch 146 144 145 (by rfl) (by decide) p144 (by decide) p145

private def e147 : MathExpr := MathExpr.binary .mul e146 e124
private theorem p147 : expression tape.fetch 147 = e147 :=
  at_mul tape.fetch 147 146 124 (by rfl) (by decide) p146 (by decide) p124

private def e148 : MathExpr := MathExpr.binary .mul e147 e127
private theorem p148 : expression tape.fetch 148 = e148 :=
  at_mul tape.fetch 148 147 127 (by rfl) (by decide) p147 (by decide) p127

private def e149 : MathExpr := MathExpr.binary .add e143 e148
private theorem p149 : expression tape.fetch 149 = e149 :=
  at_add tape.fetch 149 143 148 (by rfl) (by decide) p143 (by decide) p148

private def e150 : MathExpr := MathExpr.binary .mul e128 e149
private theorem p150 : expression tape.fetch 150 = e150 :=
  at_mul tape.fetch 150 128 149 (by rfl) (by decide) p128 (by decide) p149

private def e151 : MathExpr := MathExpr.binary .add e107 e150
private theorem p151 : expression tape.fetch 151 = e151 :=
  at_add tape.fetch 151 107 150 (by rfl) (by decide) p107 (by decide) p150

private def e152 : MathExpr := MathExpr.binary .mul e2 e8
private theorem p152 : expression tape.fetch 152 = e152 :=
  at_mul tape.fetch 152 2 8 (by rfl) (by decide) p2 (by decide) p8

private def e153 : MathExpr := MathExpr.binary .add e152 e38
private theorem p153 : expression tape.fetch 153 = e153 :=
  at_add tape.fetch 153 152 38 (by rfl) (by decide) p152 (by decide) p38

private def e154 : MathExpr := MathExpr.binary .mul e153 e72
private theorem p154 : expression tape.fetch 154 = e154 :=
  at_mul tape.fetch 154 153 72 (by rfl) (by decide) p153 (by decide) p72

private def e155 : MathExpr := MathExpr.unary .neg e154
private theorem p155 : expression tape.fetch 155 = e155 :=
  at_neg tape.fetch 155 154 0 (by rfl) (by decide) p154

private def e156 : MathExpr := MathExpr.unary .exp e155
private theorem p156 : expression tape.fetch 156 = e156 :=
  at_exp tape.fetch 156 155 0 (by rfl) (by decide) p155

private def e157 : MathExpr := MathExpr.binary .mul e4 e156
private theorem p157 : expression tape.fetch 157 = e157 :=
  at_mul tape.fetch 157 4 156 (by rfl) (by decide) p4 (by decide) p156

private def e158 : MathExpr := MathExpr.binary .mul e157 e120
private theorem p158 : expression tape.fetch 158 = e158 :=
  at_mul tape.fetch 158 157 120 (by rfl) (by decide) p157 (by decide) p120

private def e159 : MathExpr := MathExpr.binary .mul e153 e112
private theorem p159 : expression tape.fetch 159 = e159 :=
  at_mul tape.fetch 159 153 112 (by rfl) (by decide) p153 (by decide) p112

private def e160 : MathExpr := MathExpr.unary .neg e159
private theorem p160 : expression tape.fetch 160 = e160 :=
  at_neg tape.fetch 160 159 0 (by rfl) (by decide) p159

private def e161 : MathExpr := MathExpr.unary .exp e160
private theorem p161 : expression tape.fetch 161 = e161 :=
  at_exp tape.fetch 161 160 0 (by rfl) (by decide) p160

private def e162 : MathExpr := MathExpr.unary .neg e161
private theorem p162 : expression tape.fetch 162 = e162 :=
  at_neg tape.fetch 162 161 0 (by rfl) (by decide) p161

private def e163 : MathExpr := MathExpr.binary .add e5 e162
private theorem p163 : expression tape.fetch 163 = e163 :=
  at_add tape.fetch 163 5 162 (by rfl) (by decide) p5 (by decide) p162

private def e164 : MathExpr := MathExpr.unary .inv e163
private theorem p164 : expression tape.fetch 164 = e164 :=
  at_inv tape.fetch 164 163 0 (by rfl) (by decide) p163

private def e165 : MathExpr := MathExpr.binary .mul e158 e164
private theorem p165 : expression tape.fetch 165 = e165 :=
  at_mul tape.fetch 165 158 164 (by rfl) (by decide) p158 (by decide) p164

private def e166 : MathExpr := MathExpr.unary .inv e153
private theorem p166 : expression tape.fetch 166 = e166 :=
  at_inv tape.fetch 166 153 0 (by rfl) (by decide) p153

private def e167 : MathExpr := MathExpr.binary .mul e5 e166
private theorem p167 : expression tape.fetch 167 = e167 :=
  at_mul tape.fetch 167 5 166 (by rfl) (by decide) p5 (by decide) p166

private def e168 : MathExpr := MathExpr.binary .max e129 e167
private theorem p168 : expression tape.fetch 168 = e168 :=
  at_max tape.fetch 168 129 167 (by rfl) (by decide) p129 (by decide) p167

private def e169 : MathExpr := MathExpr.binary .add e168 e91
private theorem p169 : expression tape.fetch 169 = e169 :=
  at_add tape.fetch 169 168 91 (by rfl) (by decide) p168 (by decide) p91

private def e170 : MathExpr := MathExpr.binary .mul e90 e169
private theorem p170 : expression tape.fetch 170 = e170 :=
  at_mul tape.fetch 170 90 169 (by rfl) (by decide) p90 (by decide) p169

private def e171 : MathExpr := MathExpr.binary .add e168 e95
private theorem p171 : expression tape.fetch 171 = e171 :=
  at_add tape.fetch 171 168 95 (by rfl) (by decide) p168 (by decide) p95

private def e172 : MathExpr := MathExpr.binary .mul e94 e171
private theorem p172 : expression tape.fetch 172 = e172 :=
  at_mul tape.fetch 172 94 171 (by rfl) (by decide) p94 (by decide) p171

private def e173 : MathExpr := MathExpr.binary .mul e172 e172
private theorem p173 : expression tape.fetch 173 = e173 :=
  at_mul tape.fetch 173 172 172 (by rfl) (by decide) p172 (by decide) p172

private def e174 : MathExpr := MathExpr.binary .mul e173 e173
private theorem p174 : expression tape.fetch 174 = e174 :=
  at_mul tape.fetch 174 173 173 (by rfl) (by decide) p173 (by decide) p173

private def e175 : MathExpr := MathExpr.binary .mul e174 e172
private theorem p175 : expression tape.fetch 175 = e175 :=
  at_mul tape.fetch 175 174 172 (by rfl) (by decide) p174 (by decide) p172

private def e176 : MathExpr := MathExpr.binary .mul e175 e175
private theorem p176 : expression tape.fetch 176 = e176 :=
  at_mul tape.fetch 176 175 175 (by rfl) (by decide) p175 (by decide) p175

private def e177 : MathExpr := MathExpr.binary .mul e170 e176
private theorem p177 : expression tape.fetch 177 = e177 :=
  at_mul tape.fetch 177 170 176 (by rfl) (by decide) p170 (by decide) p176

private def e178 : MathExpr := MathExpr.binary .mul e177 e104
private theorem p178 : expression tape.fetch 178 = e178 :=
  at_mul tape.fetch 178 177 104 (by rfl) (by decide) p177 (by decide) p104

private def e179 : MathExpr := MathExpr.unary .log e178
private theorem p179 : expression tape.fetch 179 = e179 :=
  at_log tape.fetch 179 178 0 (by rfl) (by decide) p178

private def e180 : MathExpr := MathExpr.unary .inv e168
private theorem p180 : expression tape.fetch 180 = e180 :=
  at_inv tape.fetch 180 168 0 (by rfl) (by decide) p168

private def e181 : MathExpr := MathExpr.binary .mul e144 e180
private theorem p181 : expression tape.fetch 181 = e181 :=
  at_mul tape.fetch 181 144 180 (by rfl) (by decide) p144 (by decide) p180

private def e182 : MathExpr := MathExpr.binary .mul e181 e161
private theorem p182 : expression tape.fetch 182 = e182 :=
  at_mul tape.fetch 182 181 161 (by rfl) (by decide) p181 (by decide) p161

private def e183 : MathExpr := MathExpr.binary .mul e182 e164
private theorem p183 : expression tape.fetch 183 = e183 :=
  at_mul tape.fetch 183 182 164 (by rfl) (by decide) p182 (by decide) p164

private def e184 : MathExpr := MathExpr.binary .add e179 e183
private theorem p184 : expression tape.fetch 184 = e184 :=
  at_add tape.fetch 184 179 183 (by rfl) (by decide) p179 (by decide) p183

private def e185 : MathExpr := MathExpr.binary .mul e165 e184
private theorem p185 : expression tape.fetch 185 = e185 :=
  at_mul tape.fetch 185 165 184 (by rfl) (by decide) p165 (by decide) p184

private def e186 : MathExpr := MathExpr.binary .add e151 e185
private theorem p186 : expression tape.fetch 186 = e186 :=
  at_add tape.fetch 186 151 185 (by rfl) (by decide) p151 (by decide) p185

private def e187 : MathExpr := MathExpr.binary .mul e22 e22
private theorem p187 : expression tape.fetch 187 = e187 :=
  at_mul tape.fetch 187 22 22 (by rfl) (by decide) p22 (by decide) p22

private def e188 : MathExpr := MathExpr.binary .add e5 e187
private theorem p188 : expression tape.fetch 188 = e188 :=
  at_add tape.fetch 188 5 187 (by rfl) (by decide) p5 (by decide) p187

private def e189 : MathExpr := MathExpr.unary .sqrt e188
private theorem p189 : expression tape.fetch 189 = e189 :=
  at_sqrt tape.fetch 189 188 0 (by rfl) (by decide) p188

private def e190 : MathExpr := MathExpr.unary .sqrt e189
private theorem p190 : expression tape.fetch 190 = e190 :=
  at_sqrt tape.fetch 190 189 0 (by rfl) (by decide) p189

private def e191 : MathExpr := MathExpr.unary .inv e190
private theorem p191 : expression tape.fetch 191 = e191 :=
  at_inv tape.fetch 191 190 0 (by rfl) (by decide) p190

private def e192 : MathExpr := MathExpr.binary .mul e186 e191
private theorem p192 : expression tape.fetch 192 = e192 :=
  at_mul tape.fetch 192 186 191 (by rfl) (by decide) p186 (by decide) p191

private def e193 : MathExpr := MathExpr.varRef 0
private theorem p193 : expression tape.fetch 193 = e193 :=
  at_input tape.fetch 193 0 0 0 (by rfl)

private def e194 : MathExpr := MathExpr.varRef 1
private theorem p194 : expression tape.fetch 194 = e194 :=
  at_input tape.fetch 194 0 0 1 (by rfl)

private def e195 : MathExpr := MathExpr.varRef 2
private theorem p195 : expression tape.fetch 195 = e195 :=
  at_input tape.fetch 195 0 0 2 (by rfl)

private def e196 : MathExpr := MathExpr.varRef 3
private theorem p196 : expression tape.fetch 196 = e196 :=
  at_input tape.fetch 196 0 0 3 (by rfl)

private def e197 : MathExpr := MathExpr.binary .mul e193 e193
private theorem p197 : expression tape.fetch 197 = e197 :=
  at_mul tape.fetch 197 193 193 (by rfl) (by decide) p193 (by decide) p193

private def e198 : MathExpr := MathExpr.binary .mul e197 e193
private theorem p198 : expression tape.fetch 198 = e198 :=
  at_mul tape.fetch 198 197 193 (by rfl) (by decide) p197 (by decide) p193

private def e199 : MathExpr := MathExpr.binary .mul e195 e198
private theorem p199 : expression tape.fetch 199 = e199 :=
  at_mul tape.fetch 199 195 198 (by rfl) (by decide) p195 (by decide) p198

private def e200 : MathExpr := MathExpr.unary .sqrt e83
private theorem p200 : expression tape.fetch 200 = e200 :=
  at_sqrt tape.fetch 200 83 0 (by rfl) (by decide) p83

private def e201 : MathExpr := MathExpr.binary .mul e200 e193
private theorem p201 : expression tape.fetch 201 = e201 :=
  at_mul tape.fetch 201 200 193 (by rfl) (by decide) p200 (by decide) p193

private def e202 : MathExpr := MathExpr.binary .min e199 e201
private theorem p202 : expression tape.fetch 202 = e202 :=
  at_min tape.fetch 202 199 201 (by rfl) (by decide) p199 (by decide) p201

private def e203 : MathExpr := MathExpr.binary .mul e193 e8
private theorem p203 : expression tape.fetch 203 = e203 :=
  at_mul tape.fetch 203 193 8 (by rfl) (by decide) p193 (by decide) p8

private def e204 : MathExpr := MathExpr.unary .exp e203
private theorem p204 : expression tape.fetch 204 = e204 :=
  at_exp tape.fetch 204 203 0 (by rfl) (by decide) p203

private def e205 : MathExpr := MathExpr.unary .inv e204
private theorem p205 : expression tape.fetch 205 = e205 :=
  at_inv tape.fetch 205 204 0 (by rfl) (by decide) p204

private def e206 : MathExpr := MathExpr.binary .mul e202 e205
private theorem p206 : expression tape.fetch 206 = e206 :=
  at_mul tape.fetch 206 202 205 (by rfl) (by decide) p202 (by decide) p205

private def e207 : MathExpr := MathExpr.binary .mul e195 e193
private theorem p207 : expression tape.fetch 207 = e207 :=
  at_mul tape.fetch 207 195 193 (by rfl) (by decide) p195 (by decide) p193

private def e208 : MathExpr := MathExpr.unary .sqrt e21
private theorem p208 : expression tape.fetch 208 = e208 :=
  at_sqrt tape.fetch 208 21 0 (by rfl) (by decide) p21

private def e209 : MathExpr := MathExpr.binary .mul e207 e208
private theorem p209 : expression tape.fetch 209 = e209 :=
  at_mul tape.fetch 209 207 208 (by rfl) (by decide) p207 (by decide) p208

private def e210 : MathExpr := MathExpr.unary .inv e209
private theorem p210 : expression tape.fetch 210 = e210 :=
  at_inv tape.fetch 210 209 0 (by rfl) (by decide) p209

private def e211 : MathExpr := MathExpr.binary .mul e5 e210
private theorem p211 : expression tape.fetch 211 = e211 :=
  at_mul tape.fetch 211 5 210 (by rfl) (by decide) p5 (by decide) p210

private def e212 : MathExpr := MathExpr.binary .min e206 e211
private theorem p212 : expression tape.fetch 212 = e212 :=
  at_min tape.fetch 212 206 211 (by rfl) (by decide) p206 (by decide) p211

private def e213 : MathExpr := MathExpr.rational ((12 : ℚ) / (125 : ℚ))
private theorem p213 : expression tape.fetch 213 = e213 :=
  (at_literal tape.fetch 213 0 0 (876900982398541750922210899629769811793559525785600000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (876900982398541750922210899629769811793559525785600000000000000000 : Int) (12 : Int) (125 : Int) (by decide) (by decide)))

private def e214 : MathExpr := MathExpr.unary .inv e196
private theorem p214 : expression tape.fetch 214 = e214 :=
  at_inv tape.fetch 214 196 0 (by rfl) (by decide) p196

private def e215 : MathExpr := MathExpr.binary .mul e1 e214
private theorem p215 : expression tape.fetch 215 = e215 :=
  at_mul tape.fetch 215 1 214 (by rfl) (by decide) p1 (by decide) p214

private def e216 : MathExpr := MathExpr.unary .sqrt e215
private theorem p216 : expression tape.fetch 216 = e216 :=
  at_sqrt tape.fetch 216 215 0 (by rfl) (by decide) p215

private def e217 : MathExpr := MathExpr.binary .mul e194 e216
private theorem p217 : expression tape.fetch 217 = e217 :=
  at_mul tape.fetch 217 194 216 (by rfl) (by decide) p194 (by decide) p216

private def e218 : MathExpr := MathExpr.unary .inv e189
private theorem p218 : expression tape.fetch 218 = e218 :=
  at_inv tape.fetch 218 189 0 (by rfl) (by decide) p189

private def e219 : MathExpr := MathExpr.binary .mul e217 e218
private theorem p219 : expression tape.fetch 219 = e219 :=
  at_mul tape.fetch 219 217 218 (by rfl) (by decide) p217 (by decide) p218

private def e220 : MathExpr := MathExpr.binary .min e213 e219
private theorem p220 : expression tape.fetch 220 = e220 :=
  at_min tape.fetch 220 213 219 (by rfl) (by decide) p213 (by decide) p219

private def e221 : MathExpr := MathExpr.rational ((3 : ℚ) / (1000 : ℚ))
private theorem p221 : expression tape.fetch 221 = e221 :=
  (at_literal tape.fetch 221 0 0 (27403155699954429716319090613430306618548735180800000000000000000 : Int) (by rfl)).trans
    (formula_rational_congr (scaled_literal_fraction (27403155699954429716319090613430306618548735180800000000000000000 : Int) (3 : Int) (1000 : Int) (by decide) (by decide)))

private def e222 : MathExpr := MathExpr.binary .add e220 e221
private theorem p222 : expression tape.fetch 222 = e222 :=
  at_add tape.fetch 222 220 221 (by rfl) (by decide) p220 (by decide) p221

private def e223 : MathExpr := MathExpr.binary .mul e212 e192
private theorem p223 : expression tape.fetch 223 = e223 :=
  at_mul tape.fetch 223 212 192 (by rfl) (by decide) p212 (by decide) p192

private def e224 : MathExpr := MathExpr.binary .add e222 e223
private theorem p224 : expression tape.fetch 224 = e224 :=
  at_add tape.fetch 224 222 223 (by rfl) (by decide) p222 (by decide) p223

theorem formula : expression tape.fetch 224 = profilePriceExpr 2 false := by
  refine p224.trans ?_
  certify_profile_formula
#print axioms formula
end ProfileTape2positive
