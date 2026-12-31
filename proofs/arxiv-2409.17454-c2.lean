import OMAStatements.S_arxiv_2409_17454_c2
import Mathlib

namespace OMA.SPA
open OMA.S_arxiv_2409_17454_c2

section example3

/-- The quotient acting on the abelian normal subgroup: the group of order 27 and exponent 3. -/
structure H where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  deriving DecidableEq, Fintype

namespace H
instance : Mul H := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.y * b.x⟩⟩
instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Inv H := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.y * a.x⟩⟩
lemma mul_def (a b : H) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.y * b.x⟩ := rfl
lemma one_def : (1 : H) = ⟨0, 0, 0⟩ := rfl
lemma inv_def (a : H) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.y * a.x⟩ := rfl
instance : Group H := Group.ofLeftAxioms
  (by intro a b c; simp only [mul_def, H.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)
  (by intro a; simp [mul_def, one_def])
  (by intro a; simp only [mul_def, one_def, inv_def, H.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)
/-- The number of an element. -/
def code (a : H) : ℕ := 9 * a.x.val + 3 * a.y.val + a.z.val
end H

/-- Table of the action, 7 × 7 matrices modulo 9, one hexadecimal digit per entry. -/
def tM : ℕ := 0x100002001000100010000220100000201006000070033000110000200100010001000022010100020100600007003300311000020010001000100002201020002010060000700330061100002001000200010000120102000101006000070033003110000200100020001000012010000010100600007003300611000020010002000100001201010001010060000700330001100002001000000010000020101000001006000070033006110000200100000001000002010200000100600007003300011000020010000000100000201000000010060000700330031100001001000100010000210102000201003000070066006110000100100010001000021010000020100300007006600011000010010001000100002101010002010030000700660031100001001000200010000110100000101003000070066003110000100100020001000011010100010100300007006600611000010010002000100001101020001010030000700660001100001001000000010000010101000001003000070066000110000100100000001000001010200000100300007006600311000010010000000100000101000000010030000700660061100000001000100010000200101000201000000010000003110000000100010001000020010200020100000001000000611000000010001000100002001000002010000000100000001100000001000200010000100101000101000000010000003110000000100020001000010010200010100000001000000611000000010002000100001001000001010000000100000001100000001000000010000000101000001000000010000003110000000100000001000000010200000100000001000000611000000010000000100000001000000010000000100000001

/-- Table of the cocycle, vectors of length 7 modulo 9, one hexadecimal digit per entry. -/
def tF : ℕ := 0x306035130603813060321303035130303813030321300032030003203000320336630136063613606361633635166663216666321030631006363400636310066004106600710000071066002106600510000051066003006600300000000066330106633610003301663337166333416063371360338036033203033320660337166033416603311366334136633113663371063337006333100633340066005100000510000081066004100000410000071066003000000000000000636637166063416606341033633106663010666301330638036363203636380060035106003810030381066033106603610000361063034006303400060310000003100000610000001000003100000610000001000000000000000000000303635133663213366321600637063363106336370006630003063300306300366636136663613666361663630066363606636330060636006063300606300066004106600710000071066005006600500000020066003006600300000000006033100603610060301003030000303000030300000030000003000000300666337166633416003371363338036333203063320060336006033000033300066005100000510000081066004000000100000010066003000000000000000666337166633416003371363338036333203063320060336006033000033300066035100003510000381063034000603100060310060033000303000030300000003100000610000001000000000000000000000000000000000000000000633331063333406663340330335033033803633380036330003633300603330363631036363703066310660638066063506036380066636006663300006360066007006600700000040066005006600500000020066003006600300000000303635033663803366350600637063363106336370006630003063300306300663338060633806063320360337030333703033310066336000033600003300066005000000200000020066004000000100000010066003000000000000000006030000603000060300003030000303000030300000030000003000000300006030000603000060300003030000303000030300000030000003000000300000000000000000000000000000000000000000000000000000000000000000306035130603813060321303035130303813030321300032030003203000320333600136660613666061633605166660216666021033601006660400666010066004106600710000071066002106600510000051066003006600300000000066330106633610003301663337166333416063371360338036033203033320666307166630416663011366304136630113663071066307006630100663040066005100000510000081066004100000410000071066003000000000000000636637166063416606341033633106663010666301330638036363203636380066005106600810000081066003106600610000061066004006600400000010000003100000610000001000003100000610000001000000000000000000000303635133663213366321600637063363106336370006630003063300306300366606136660613666061666600066660606666030066606006660300666000066004106600710000071066005006600500000020066003006600300000000006033100603610060301003030000303000030300000030000003000000300666307166630416003071366308036630203003020066306006630000003000066005100000510000081066004000000100000010066003000000000000000666337166633416003371363338036333203063320060336006033000033300066005100000510000081066004000000100000010066003000000000000000000003100000610000001000000000000000000000000000000000000000000633331063333406663340330335033033803633380036330003633300603330366601036660703006010666608066660506006080066606006660300006060066007006600700000040066005006600500000020066003006600300000000303635033663803366350600637063363106336370006630003063300306300666308060030806003020366307030030703003010066306000030600003000066005000000200000020066004000000100000010066003000000000000000006030000603000060300003030000303000030300000030000003000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303005130300813030021303005130300813030021303002030300203030020333600136660613666061633605166660216666021033601006660400666010066004106600710000071066002106600510000051066003006600300000000063300106330610063001663307166330416063071363308036330203063020666307166630416663011366304136630113663071066307006630100663040066005100000510000081066004100000410000071066003000000000000000633607166660416666041033603106660010666001333608036660203666080066005106600810000081066003106600610000061066004006600400000010000003100000610000001000003100000610000001000000000000000000000303605133660213366021603607063660106366070003600003660300366000366606136660613666061666600066660606666030066606006660300666000066004106600710000071066005006600500000020066003006600300000000006003100600610060001006000000600000060000006000000600000060000666307166630416003071366308036630203003020066306006630000003000066005100000510000081066004000000100000010066003000000000000000666307166630416003071366308036630203003020066306006630000003000066005100000510000081066004000000100000010066003000000000000000000003100000610000001000000000000000000000000000000000000000000636301063630406603040336305033630803603080036300003630300603030366601036660703006010666608066660506006080066606006660300006060066007006600700000040066005006600500000020066003006600300000000306605033060803306050606607063060106306070006600003060300306000666308060030806003020366307030030703003010066306000030600003000066005000000200000020066004000000100000010066003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Entries of the action matrices and of the cocycle. -/
def mN (a : H) (i j : ℕ) : ℕ := (tM >>> (4 * (49 * a.code + 7 * i + j))) % 16
def fN (a b : H) (i : ℕ) : ℕ := (tF >>> (4 * (189 * a.code + 7 * b.code + i))) % 16
/-- The scale of a coordinate: the last five coordinates are multiples of 3. -/
def sN (i : ℕ) : ℕ := if i < 2 then 1 else 3

/-- The generators of `H`. -/
def gens : List H := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩]

set_option maxRecDepth 100000 in
lemma mN_one : ∀ i j : Fin 7, (sN i * mN 1 i j) % 9 = if i = j then sN i else 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma mN_mul : ∀ a : H, ∀ b ∈ gens, ∀ i k : Fin 7,
    (sN i * (mN a i 0 * mN b 0 k + mN a i 1 * mN b 1 k + mN a i 2 * mN b 2 k + mN a i 3 * mN b 3 k +
      mN a i 4 * mN b 4 k + mN a i 5 * mN b 5 k + mN a i 6 * mN b 6 k)) % 9 = (sN i * mN (a * b) i k) % 9 := by
  decide +kernel

/-- The scaling is respected by the action. -/
lemma mN_ok : ∀ a : H, ∀ i k : Fin 7, (3 * sN i * mN a i k) % 9 = 0 ∨ sN k = 1 := by decide +kernel

lemma fN_ok : ∀ a b : H, ∀ k : Fin 7, (3 * fN a b k) % 9 = 0 ∨ sN k = 1 := by decide +kernel

lemma fN_one : ∀ a : H, ∀ k : Fin 7, fN 1 a k = 0 ∧ fN a 1 k = 0 := by decide +kernel

lemma fN_coc : ∀ a b : H, ∀ l ∈ gens, ∀ k : Fin 7,
    (fN a b 0 * mN l 0 k + fN a b 1 * mN l 1 k + fN a b 2 * mN l 2 k + fN a b 3 * mN l 3 k +
      fN a b 4 * mN l 4 k + fN a b 5 * mN l 5 k + fN a b 6 * mN l 6 k + fN (a * b) l k) % 9 =
    (fN b l k + fN a (b * l) k) % 9 := by
  decide +kernel

abbrev V := Fin 7 → ZMod 9

lemma cast_eq {x y : ℕ} (h : x % 9 = y % 9) : (x : ZMod 9) = y := (ZMod.natCast_eq_natCast_iff' x y 9).mpr h

/-- The action on row vectors. -/
def act (v : V) (a : H) : V := fun k => ∑ i, v i * (mN a i k : ZMod 9)

/-- The cocycle. -/
def F (a b : H) : V := fun k => (fN a b k : ZMod 9)

/-- The vectors whose last five coordinates are multiples of 3. -/
def Ok (v : V) : Prop := ∃ w : V, v = fun i : Fin 7 => (sN i : ZMod 9) * w i

lemma ok_iff (v : V) : Ok v ↔ ∀ i : Fin 7, 3 * v i = 0 ∨ sN i = 1 := by
  constructor
  · rintro ⟨w, rfl⟩ i
    by_cases h : sN i = 1
    · exact Or.inr h
    · left
      have : sN i = 3 := by unfold sN at h ⊢; split_ifs at h ⊢ <;> simp_all
      change 3 * ((sN i : ZMod 9) * w i) = 0
      rw [this, ← mul_assoc]
      have : (3 : ZMod 9) * ((3 : ℕ) : ZMod 9) = 0 := by decide
      rw [this, zero_mul]
  · intro h
    have h3 : ∀ x : ZMod 9, 3 * x = 0 → ∃ y, x = 3 * y := by decide
    have : ∀ i : Fin 7, ∃ y, v i = (sN i : ZMod 9) * y := by
      intro i
      rcases h i with h1 | h1
      · by_cases h2 : sN i = 1
        · exact ⟨v i, by simp [h2]⟩
        · have : sN i = 3 := by unfold sN at h2 ⊢; split_ifs at h2 ⊢ <;> simp_all
          rw [this]; exact h3 _ h1
      · exact ⟨v i, by simp [h1]⟩
    choose w hw using this
    exact ⟨w, funext hw⟩

lemma act_add (v w : V) (a : H) : act (v + w) a = act v a + act w a := by
  funext k; simp [act, add_mul, Finset.sum_add_distrib]

lemma act_neg (v : V) (a : H) : act (-v) a = -act v a := by
  funext k; simp [act]

lemma act_smul (c : ZMod 9) (v : V) (a : H) : act (c • v) a = c • act v a := by
  funext k; simp [act, Finset.mul_sum, mul_assoc]

lemma ok_add {v w : V} (hv : Ok v) (hw : Ok w) : Ok (v + w) := by
  rw [ok_iff] at *
  intro i
  rcases hv i with h | h
  · rcases hw i with h' | h'
    · left; simp [mul_add, h, h']
    · exact Or.inr h'
  · exact Or.inr h

lemma ok_neg {v : V} (hv : Ok v) : Ok (-v) := by
  rw [ok_iff] at *
  intro i
  rcases hv i with h | h
  · left; simp [h]
  · exact Or.inr h

lemma ok_zero : Ok 0 := (ok_iff _).mpr fun i => by simp

lemma ok_act {v : V} (hv : Ok v) (a : H) : Ok (act v a) := by
  obtain ⟨w, rfl⟩ := hv
  rw [ok_iff]
  intro k
  by_cases hk : sN k = 1
  · exact Or.inr hk
  left
  simp only [act, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := (mN_ok a i k).resolve_right hk
  have h2 : ((3 * sN i * mN a i k : ℕ) : ZMod 9) = (0 : ℕ) := cast_eq h
  push_cast at h2
  linear_combination w i * h2

lemma ok_F (a b : H) : Ok (F a b) := by
  rw [ok_iff]
  intro k
  rcases fN_ok a b k with h | h
  · left
    have h2 : ((3 * fN a b k : ℕ) : ZMod 9) = (0 : ℕ) := cast_eq h
    push_cast at h2
    exact h2
  · exact Or.inr h

lemma act_one {v : V} (hv : Ok v) : act v 1 = v := by
  obtain ⟨w, rfl⟩ := hv
  funext k
  simp only [act]
  have h : ∀ i : Fin 7, (sN i : ZMod 9) * w i * (mN 1 i k : ZMod 9) = if i = k then (sN i : ZMod 9) * w i else 0 := by
    intro i
    have h1 := mN_one i k
    have h2 : ((sN i * mN 1 i k : ℕ) : ZMod 9) = ((if i = k then sN i else 0 : ℕ) : ZMod 9) := by
      apply cast_eq; rw [h1]; split_ifs
      · unfold sN; split_ifs <;> rfl
      · rfl
    push_cast at h2
    split_ifs at h2 ⊢ with h3
    · linear_combination w i * h2
    · linear_combination w i * h2
  simp [h]

lemma act_gen {v : V} (hv : Ok v) (a : H) {b : H} (hb : b ∈ gens) : act (act v a) b = act v (a * b) := by
  obtain ⟨w, rfl⟩ := hv
  funext k
  simp only [act, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := cast_eq (mN_mul a b hb i k)
  push_cast at h
  rw [Fin.sum_univ_seven]
  have h' : (sN i : ZMod 9) * ((mN a i (0 : Fin 7) : ZMod 9) * (mN b (0 : Fin 7) k : ZMod 9) + (mN a i (1 : Fin 7) : ZMod 9) * (mN b (1 : Fin 7) k : ZMod 9) + (mN a i (2 : Fin 7) : ZMod 9) * (mN b (2 : Fin 7) k : ZMod 9) + (mN a i (3 : Fin 7) : ZMod 9) * (mN b (3 : Fin 7) k : ZMod 9) +
      (mN a i (4 : Fin 7) : ZMod 9) * (mN b (4 : Fin 7) k : ZMod 9) + (mN a i (5 : Fin 7) : ZMod 9) * (mN b (5 : Fin 7) k : ZMod 9) + (mN a i (6 : Fin 7) : ZMod 9) * (mN b (6 : Fin 7) k : ZMod 9)) =
      (sN i : ZMod 9) * (mN (a * b) i k : ZMod 9) := h
  linear_combination w i * h'

/-- An induction principle: `H` is generated by `gens`. -/
lemma gen_ind (P : H → Prop) (h1 : P 1) (hm : ∀ a, P a → ∀ b ∈ gens, P (a * b)) (a : H) : P a := by
  have h : ∀ a : H, ∃ l : List H, (∀ b ∈ l, b ∈ gens) ∧ l.prod = a := by
    intro a
    refine ⟨List.replicate (a.x - a.z).val ⟨1, 0, 0⟩ ++ (List.replicate 1 ⟨0, 1, 0⟩ ++
      (List.replicate a.z.val ⟨1, 0, 0⟩ ++ List.replicate (a.y - 1).val ⟨0, 1, 0⟩)), ?_, ?_⟩
    · intro b hb
      simp only [List.mem_append, List.mem_replicate] at hb
      rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · revert a; decide +kernel
  obtain ⟨l, hl, rfl⟩ := h a
  clear h
  induction l using List.reverseRecOn with
  | nil => exact h1
  | append_singleton l b ih =>
    rw [List.prod_append, List.prod_singleton]
    exact hm _ (ih fun c hc => hl c (by simp [hc])) b (hl b (by simp))

lemma act_mul {v : V} (hv : Ok v) (a b : H) : act (act v a) b = act v (a * b) := by
  induction b using gen_ind with
  | h1 => rw [act_one (ok_act hv a), mul_one]
  | hm b ih c hc => rw [← act_gen (ok_act hv a) b hc, ih, act_gen hv _ hc, mul_assoc]

lemma F_one_left (a : H) : F 1 a = 0 := by funext k; simp [F, (fN_one a k).1]
lemma F_one_right (a : H) : F a 1 = 0 := by funext k; simp [F, (fN_one a k).2]

lemma coc_gen (a b : H) {l : H} (hl : l ∈ gens) : act (F a b) l + F (a * b) l = F b l + F a (b * l) := by
  funext k
  have h := cast_eq (fN_coc a b l hl k)
  push_cast at h
  simp only [Pi.add_apply, act, F, Fin.sum_univ_seven]
  exact h

lemma coc (a b l : H) : act (F a b) l + F (a * b) l = F b l + F a (b * l) := by
  induction l using gen_ind generalizing a b with
  | h1 => rw [act_one (ok_F a b), F_one_right, F_one_right, mul_one]; abel
  | hm l ih c hc =>
    have e1 := coc_gen (a * b) l hc
    have e2 := coc_gen b l hc
    have e3 := coc_gen a (b * l) hc
    have e4 := congrArg (fun v => act v c) (ih a b)
    simp only [act_add] at e4
    rw [act_mul (ok_F a b)] at e4
    have e5 : F (a * b) (l * c) = act (F (a * b) l) c + F (a * b * l) c - F l c := by rw [e1]; abel
    have e6 : F b (l * c) = act (F b l) c + F (b * l) c - F l c := by rw [e2]; abel
    have e7 : F a (b * (l * c)) = act (F a (b * l)) c + F (a * (b * l)) c - F (b * l) c := by
      rw [e3, mul_assoc]; abel
    rw [e5, e6, e7]
    have e8 : act (F a b) (l * c) = act (F b l) c + act (F a (b * l)) c - act (F (a * b) l) c := by
      rw [← e4]; abel
    rw [e8, mul_assoc a b l]; abel

/-- The group of order `3 ^ 12`. -/
structure G where
  h : H
  v : V
  ok : Ok v

namespace G
lemma ext {a b : G} (h1 : a.h = b.h) (h2 : a.v = b.v) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

instance : Mul G := ⟨fun a b => ⟨a.h * b.h, F a.h b.h + act a.v b.h + b.v,
  ok_add (ok_add (ok_F _ _) (ok_act a.ok _)) b.ok⟩⟩
instance : One G := ⟨⟨1, 0, ok_zero⟩⟩
instance : Inv G := ⟨fun a => ⟨a.h⁻¹, -act (F a.h⁻¹ a.h + a.v) a.h⁻¹,
  ok_neg (ok_act (ok_add (ok_F _ _) a.ok) _)⟩⟩
lemma mul_h (a b : G) : (a * b).h = a.h * b.h := rfl
lemma mul_v (a b : G) : (a * b).v = F a.h b.h + act a.v b.h + b.v := rfl
lemma one_h : (1 : G).h = 1 := rfl
lemma one_v : (1 : G).v = 0 := rfl
lemma inv_h (a : G) : (a⁻¹).h = a.h⁻¹ := rfl
lemma inv_v (a : G) : (a⁻¹).v = -act (F a.h⁻¹ a.h + a.v) a.h⁻¹ := rfl
instance : Group G := Group.ofLeftAxioms
  (by
    intro a b c
    apply G.ext
    · simp only [mul_h, mul_assoc]
    · simp only [mul_h, mul_v, act_add, act_mul a.ok]
      have := coc a.h b.h c.h
      rw [show F (a.h * b.h) c.h = F b.h c.h + F a.h (b.h * c.h) - act (F a.h b.h) c.h by rw [← this]; abel]
      abel)
  (by
    intro a
    apply G.ext
    · simp [mul_h, one_h]
    · have : act (0 : V) a.h = 0 := by funext k; simp [act]
      simp [mul_v, one_h, one_v, F_one_left, this])
  (by
    intro a
    apply G.ext
    · simp [mul_h, inv_h, one_h]
    · rw [mul_v, inv_v, inv_h, act_neg, act_mul (ok_add (ok_F _ _) a.ok), inv_mul_cancel,
        act_one (ok_add (ok_F _ _) a.ok), one_v]
      abel)
end G

/-- The rows of `1 + a + a²`. -/
def nN (a : H) (i j : ℕ) : ℕ := (if i = j then 1 else 0) + mN a i j + mN (a * a) i j

lemma nN_three : ∀ a : H, ∀ i k : Fin 7, (3 * sN i * nN a i k) % 9 = 0 := by decide +kernel

lemma nN_small : ∀ a : H, ∀ i k : Fin 7, (sN i * nN a i k) % 9 = 0 ∨ i = 0 ∨ i = 1 := by decide +kernel

lemma H_cube : ∀ a : H, a * a * a = 1 := by decide +kernel

/-- The vector of the cube of `(a, 0)`. -/
def qN (a : H) (k : ℕ) : ℕ := fN a a 0 * mN a 0 k + fN a a 1 * mN a 1 k + fN a a 2 * mN a 2 k +
  fN a a 3 * mN a 3 k + fN a a 4 * mN a 4 k + fN a a 5 * mN a 5 k + fN a a 6 * mN a 6 k + fN (a * a) a k

/-- Coordinates of cubes. -/
def cN (a : H) (s t : ℕ) (k : ℕ) : ℕ := (qN a k + s * nN a 0 k + t * nN a 1 k) % 9

lemma cube_vec (g : G) : (g * g * g).h = 1 ∧
    (g * g * g).v = act (F g.h g.h) g.h + F (g.h * g.h) g.h + (g.v + act g.v g.h + act g.v (g.h * g.h)) := by
  refine ⟨by simp only [G.mul_h, H_cube], ?_⟩
  simp only [G.mul_h, G.mul_v, act_add, act_mul g.ok]
  abel

/-- `1 + a + a²` applied to a vector. -/
def nv (v : V) (a : H) : V := v + act v a + act v (a * a)

lemma nv_eq (v : V) (a : H) : nv v a = fun k : Fin 7 => ∑ i, v i * (nN a i k : ZMod 9) := by
  funext k
  simp only [nv, Pi.add_apply, act, nN]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma nv_sub (v w : V) (a : H) : nv v a - nv w a = nv (v - w) a := by
  simp only [nv, sub_eq_add_neg, act_add, act_neg]; abel

lemma nv_zero {v : V} (hv : Ok v) (h3 : ∀ i, 3 * v i = 0) (a : H) : nv v a = 0 := by
  obtain ⟨w, rfl⟩ := hv
  rw [nv_eq]
  funext k
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := cast_eq (y := 0) (nN_three a i k)
  push_cast at h
  have h4 : ∀ x : ZMod 9, 3 * x = 0 → ∃ y, x = 3 * y := by decide
  by_cases hs : sN i = 1
  · have h5 := h3 i
    simp only [hs, Nat.cast_one, one_mul] at h5 h ⊢
    obtain ⟨y, hy⟩ := h4 _ h5
    rw [hy]; linear_combination y * h
  · have h6 := (nN_small a i k).resolve_right (by
      rintro (rfl | rfl)
      · exact hs rfl
      · exact hs rfl)
    have h7 := cast_eq (y := 0) h6
    push_cast at h7
    linear_combination w i * h7

/-- Two elements are related if they agree up to elements of order 3. -/
def R (x y : G) : Prop := x.h = y.h ∧ ∀ k, 3 * x.v k = 3 * y.v k

lemma R_mul {x y : G} (h : R x y) (z : G) : R (x * z) (y * z) := by
  refine ⟨by rw [G.mul_h, G.mul_h, h.1], fun k => ?_⟩
  have h1 : act (3 • x.v) z.h = act (3 • y.v) z.h := by
    congr 1; funext i; simpa using h.2 i
  have h2 := congrFun h1 k
  have e : ∀ v : V, act (3 • v) z.h k = 3 * act v z.h k := by
    intro v
    have : (3 • v : V) = (3 : ZMod 9) • v := by funext i; simp
    rw [this, act_smul]; rfl
  rw [e, e] at h2
  simp only [G.mul_v, Pi.add_apply, h.1, mul_add]
  rw [h2]

lemma cube_of_R {x y : G} (h : R x y) : x * x * x = y * y * y := by
  apply G.ext
  · rw [(cube_vec x).1, (cube_vec y).1]
  · rw [(cube_vec x).2, (cube_vec y).2, h.1]
    congr 1
    have := nv_sub x.v y.v y.h
    have ho : Ok (x.v - y.v) := by rw [sub_eq_add_neg]; exact ok_add x.ok (ok_neg y.ok)
    rw [nv_zero ho (fun i => by rw [Pi.sub_apply, mul_sub, h.2 i, sub_self]), sub_eq_zero] at this
    exact this

/-- Table that recovers an element (up to elements of order 3) from its cube. -/
def tI : ℕ := 0xa100009c00009a00000000000000000000005034184d31154a2e129f00009d00009b00000000000000000000004f331a4c3017492d14a000009e00009900000000000000000000004e35194b3216482f13007b00007a0000760000d50000d30000d100472a1044270d41240a007c0000780000770000d60000d40000cf00462c0f43290c402609007d0000790000750000d70000d20000d000452b1142280e3f250b000000000000000000e80000e40000e300000000b20000af0000ac000000000000000000e90000e50000e100000000b30000b00000ad000000000000000000e70000e60000e200000000b10000ae0000ab0000000000000000000000000000000000000000bc0000b90000b60000000000000000000000000000000000000000ba0000b70000b40000000000000000000000000000000000000000bb0000b80000b50000000000000000000000000000000000000000a90000a60000a30000000000000000000000000000000000000000aa0000a70000a40000000000000000000000000000000000000000a80000a50000a200000000000000000000000000000000000000006000005d00005a00000000000000000000000000000000000000006100005e00005b00000000000000000000000000000000000000006200005f00005c97850095810090800000cc0000ca0000c80000006a000067000064988600938200917e0000cd0000cb0000c60000006b000068000065968400948300927f0000ce0000c90000c700000069000066000063007300006f00006e00f00000ef0000eb0000000058000055000052007400007000006c00f10000ed0000ec0000000059000056000053007200007100006d00f20000ee0000ea0000000057000054000051000000000000000000de0000dd0000d90000000000000000000000000000000000000000df0000db0000da0000000000000000000000000000000000000000e00000dc0000d800000000000000000000008f00008a000088000000c40000c20000bd000000000000000000008d00008b000089000000c50000c00000be000000000000000000008e00008c000087000000c30000c10000bf000000000000000000000000000000000000000000000000000000003e23083b2005381d020000000000000000000000000000000000003d22073a1f04371c010000000000000000000000000000000000003c2106391e03361b00

def key (a : H) (s t : ℕ) : ℕ := cN a s t 0 + 9 * (cN a s t 1 + 9 * (cN a s t 2 + 9 * (cN a s t 3 +
  9 * (cN a s t 4 + 9 * (cN a s t 5 + 9 * cN a s t 6)))))

def back (n : ℕ) : ℕ := (tI >>> (8 * (n % 891))) % 256

lemma back_key : ∀ a : H, ∀ s t : Fin 3, back (key a s t) = 9 * a.code + 3 * s + t := by decide +kernel

lemma code_inj : ∀ a b : H, a.code = b.code → a = b := by decide +kernel

lemma cN_inj (a b : H) (s t s' t' : Fin 3) (h : ∀ k : Fin 7, cN a s t k = cN b s' t' k) :
    a = b ∧ s = s' ∧ t = t' := by
  have h0 : cN a s t 0 = cN b s' t' 0 := h 0
  have h1 : cN a s t 1 = cN b s' t' 1 := h 1
  have h2 : cN a s t 2 = cN b s' t' 2 := h 2
  have h3 : cN a s t 3 = cN b s' t' 3 := h 3
  have h4 : cN a s t 4 = cN b s' t' 4 := h 4
  have h5 : cN a s t 5 = cN b s' t' 5 := h 5
  have h6 : cN a s t 6 = cN b s' t' 6 := h 6
  have hk : key a s t = key b s' t' := by simp only [key, h0, h1, h2, h3, h4, h5, h6]
  have e := back_key a s t
  rw [hk, back_key] at e
  have := s.2; have := t.2; have := s'.2; have := t'.2
  exact ⟨code_inj a b (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

lemma cube_coord (x : G) : ∃ s t : Fin 3, 3 * x.v 0 = 3 * ((s.val : ℕ) : ZMod 9) ∧
    3 * x.v 1 = 3 * ((t.val : ℕ) : ZMod 9) ∧ ∀ k : Fin 7, (x * x * x).v k = (cN x.h s t k : ZMod 9) := by
  have h4 : ∀ x : ZMod 9, ∃ s : Fin 3, ∃ y, x = ((s.val : ℕ) : ZMod 9) + 3 * y := by decide
  have h9 : (9 : ZMod 9) = 0 := by decide
  obtain ⟨s, y, hs⟩ := h4 (x.v 0)
  obtain ⟨t, z, ht⟩ := h4 (x.v 1)
  refine ⟨s, t, by rw [hs]; linear_combination y * h9, by rw [ht]; linear_combination z * h9, fun k => ?_⟩
  have e1 : ((cN x.h s t k : ℕ) : ZMod 9) = ((qN x.h k + s * nN x.h 0 k + t * nN x.h 1 k : ℕ) : ZMod 9) :=
    cast_eq (by unfold cN; exact Nat.mod_mod _ _)
  rw [e1, (cube_vec x).2]
  have e2 : (act (F x.h x.h) x.h + F (x.h * x.h) x.h) k = (qN x.h k : ZMod 9) := by
    simp only [Pi.add_apply, act, F, Fin.sum_univ_seven, qN]
    push_cast; rfl
  have e3 : nv x.v x.h k = ∑ i, x.v i * (nN x.h i k : ZMod 9) := congrFun (nv_eq x.v x.h) k
  have e4 : ∑ i, x.v i * (nN x.h i k : ZMod 9) = x.v 0 * (nN x.h 0 k : ZMod 9) + x.v 1 * (nN x.h 1 k : ZMod 9) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin 7)))]
    · rw [Finset.sum_pair (by decide)]; rfl
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h7 := cast_eq (y := 0) ((nN_small x.h i k).resolve_right (by tauto))
      push_cast at h7
      obtain ⟨w, hw⟩ := x.ok
      rw [hw]; linear_combination w i * h7
  have h0 := cast_eq (y := 0) (nN_three x.h 0 k)
  have h1 := cast_eq (y := 0) (nN_three x.h 1 k)
  have s0 : sN (0 : Fin 7) = 1 := rfl
  have s1 : sN (1 : Fin 7) = 1 := rfl
  rw [s0] at h0; rw [s1] at h1
  push_cast at h0 h1
  have h0' : (3 : ZMod 9) * 1 * (nN x.h 0 k : ZMod 9) = 0 := h0
  have h1' : (3 : ZMod 9) * 1 * (nN x.h 1 k : ZMod 9) = 0 := h1
  rw [Pi.add_apply, e2]
  change _ + nv x.v x.h k = _
  rw [e3, e4, hs, ht]
  push_cast
  linear_combination y * h0' + z * h1'

lemma R_of_cube {x y : G} (h : x * x * x = y * y * y) : R x y := by
  obtain ⟨s, t, h1, h2, h3⟩ := cube_coord x
  obtain ⟨s', t', h1', h2', h3'⟩ := cube_coord y
  have hk : ∀ k : Fin 7, cN x.h s t k = cN y.h s' t' k := by
    intro k
    have e : ((cN x.h s t k : ℕ) : ZMod 9) = (cN y.h s' t' k : ℕ) := by rw [← h3, ← h3', h]
    have := (ZMod.natCast_eq_natCast_iff' _ _ 9).mp e
    unfold cN at this ⊢
    rwa [Nat.mod_mod, Nat.mod_mod] at this
  obtain ⟨e1, rfl, rfl⟩ := cN_inj _ _ _ _ _ _ hk
  refine ⟨e1, fun k => ?_⟩
  by_cases hk : sN k = 1
  · have : k = 0 ∨ k = 1 := by revert hk; revert k; decide
    rcases this with rfl | rfl
    · rw [h1, h1']
    · rw [h2, h2']
  · rw [((ok_iff _).mp x.ok k).resolve_right hk, ((ok_iff _).mp y.ok k).resolve_right hk]

lemma cube_iff (x y : G) : x ^ 3 = y ^ 3 ↔ R x y := by
  have : ∀ x : G, x ^ 3 = x * x * x := fun x => by rw [pow_succ, pow_two]
  rw [this, this]
  exact ⟨R_of_cube, cube_of_R⟩

lemma semi3 : SemiAbelian G 3 := by
  intro a b
  have h1 : (a * b) ^ 3 = 1 ↔ R (a * b) 1 := by rw [← cube_iff, one_pow]
  have h2 : a ^ 3 * b ^ 3 = 1 ↔ R a b⁻¹ := by rw [← cube_iff, inv_pow, mul_eq_one_iff_eq_inv]
  rw [h1, h2]
  constructor
  · intro h; have := R_mul h b⁻¹; simpa using this
  · intro h; have := R_mul h b; simpa using this

/-- Powers of elements of the abelian normal subgroup. -/
lemma pow_vec {x : G} (hx : x.h = 1) (n : ℕ) : (x ^ n).h = 1 ∧ (x ^ n).v = n • x.v := by
  induction n with
  | zero => exact ⟨rfl, by rw [zero_smul]; rfl⟩
  | succ n ih =>
    rw [pow_succ]
    refine ⟨by rw [G.mul_h, ih.1, hx, one_mul], ?_⟩
    rw [G.mul_v, ih.1, ih.2, hx, F_one_left, zero_add, act_one, succ_nsmul]
    rw [← ih.2]; exact (x ^ n).ok

lemma nine (x : G) : (x ^ 9).h = 1 ∧ (x ^ 9).v = 3 • (x * x * x).v := by
  have h : x ^ 9 = (x * x * x) ^ 3 := by
    rw [show x * x * x = x ^ 3 by rw [pow_succ, pow_two], ← pow_mul]
  rw [h]
  exact pow_vec (cube_vec x).1 3

lemma pgroup : IsPGroup 3 G := by
  intro x
  refine ⟨3, ?_⟩
  have h : x ^ 3 ^ 3 = (x * x * x) ^ 9 := by
    rw [show x * x * x = x ^ 3 by rw [pow_succ, pow_two], ← pow_mul]
    norm_num
  rw [h]
  obtain ⟨h1, h2⟩ := pow_vec (cube_vec x).1 9
  apply G.ext h1
  rw [h2, G.one_v]
  funext k
  have h9 : (9 : ZMod 9) = 0 := by decide
  simp [h9]

instance : Finite G := by
  refine Finite.of_injective (fun x : G => (x.h, x.v)) fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  exact G.ext h.1 h.2

/-- The two elements that violate the condition for 9. -/
def ga : G := ⟨⟨1, 1, 0⟩, 0, ok_zero⟩
def gb : G := ⟨⟨0, 2, 0⟩, ![8, 0, 0, 0, 0, 0, 0], (ok_iff _).mpr (by decide)⟩

lemma not_semi9 : ¬ SemiAbelian G (3 ^ 2) := by
  intro h
  have h1 := h ga gb
  have h2 : (ga * gb) ^ 9 = 1 := by
    apply G.ext (nine _).1
    rw [(nine _).2, G.one_v]
    decide +kernel
  have h3 := h1.mp h2
  have h4 := congrArg G.v h3
  rw [G.mul_v, (show (ga ^ 3 ^ 2).h = 1 from (nine ga).1), (show (gb ^ 3 ^ 2).h = 1 from (nine gb).1),
    F_one_left, act_one (ga ^ 3 ^ 2).ok, (show (ga ^ 3 ^ 2).v = _ from (nine ga).2),
    (show (gb ^ 3 ^ 2).v = _ from (nine gb).2), G.one_v] at h4
  revert h4
  decide +kernel

end example3
end OMA.SPA


namespace OMA.MET
open OMA.S_arxiv_2409_17454_c2 Finset
open scoped commutatorElement

/-! ### Two congruences of polynomials modulo a prime -/

open Polynomial in
lemma lift_mod (p : ℕ) (A B : ℤ[X]) (h : A.map (Int.castRingHom (ZMod p)) = B.map (Int.castRingHom (ZMod p))) :
    ∃ q : ℤ[X], A = B + C (p : ℤ) * q := by
  have h1 : C (p : ℤ) ∣ A - B := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun P => P.coeff i) h
    simp only [coeff_map, eq_intCast] at this
    rw [coeff_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd _ p]
    push_cast; rw [this, sub_self]
  obtain ⟨q, hq⟩ := h1
  exact ⟨q, by rw [← hq]; ring⟩

open Polynomial in
lemma geom_mod (p : ℕ) [Fact p.Prime] : ∃ q : ℤ[X], ∑ i ∈ range p, (X : ℤ[X]) ^ i = (X - 1) ^ (p - 1) + C (p : ℤ) * q := by
  apply lift_mod
  have hp := (Fact.out : p.Prime).pos
  have h : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_right_cancel₀ h
  simp only [Polynomial.map_sum, Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_one]
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp, sub_pow_char]
  simp

open Polynomial in
lemma geom2_mod (p : ℕ) [Fact p.Prime] :
    ∃ q : ℤ[X], ∑ k ∈ range p, ∑ i ∈ range k, (X : ℤ[X]) ^ i = (X - 1) ^ (p - 2) + C (p : ℤ) * q := by
  apply lift_mod
  have hp := (Fact.out : p.Prime).two_le
  have h : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_right_cancel₀ h
  simp only [Polynomial.map_sum, Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_one]
  rw [Finset.sum_mul]
  simp only [geom_sum_mul]
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, sum_sub_distrib]
  apply mul_right_cancel₀ h
  rw [sub_mul, geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (by omega), sub_pow_char]
  simp

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `1 + r + ... + r^(n-1)`. -/
def N (n : ℕ) (r : R) : R := ∑ i ∈ range n, r ^ i

/-- The exponent of the commutator in the formula for `(ab)^n`. -/
def f (n : ℕ) (r s : R) : R := ∑ k ∈ range n, r ^ k * N k s

lemma N_tors (p : ℕ) [Fact p.Prime] (r : R) {u : M} (hu : (p : R) • u = 0) : N p r • u = (r - 1) ^ (p - 1) • u := by
  obtain ⟨q, hq⟩ := geom_mod p
  have := congrArg (Polynomial.aeval r) hq
  simp only [map_sum, map_pow, Polynomial.aeval_X, map_add, map_mul, map_sub, map_one, Polynomial.aeval_C] at this
  rw [N, this, add_smul, mul_comm, mul_smul]
  simp [hu]

lemma f_tors (p : ℕ) [Fact p.Prime] (r s : R) {u : M} (hu : (p : R) • u = 0) (hr : r • u = u) :
    f p r s • u = (s - 1) ^ (p - 2) • u := by
  obtain ⟨q, hq⟩ := geom2_mod p
  have := congrArg (Polynomial.aeval s) hq
  simp only [map_sum, map_pow, Polynomial.aeval_X, map_add, map_mul, map_sub, map_one, Polynomial.aeval_C] at this
  have h1 : f p r s • u = (∑ k ∈ range p, ∑ i ∈ range k, s ^ i) • u := by
    simp only [f, sum_smul]
    refine sum_congr rfl fun k _ => ?_
    have h2 : ∀ k : ℕ, r ^ k • u = u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hr, ih]
    rw [mul_comm, mul_smul, h2, N, sum_smul]
  rw [h1, this, add_smul, mul_comm, mul_smul]
  simp [hu]

lemma f_mod (p : ℕ) [Fact p.Prime] {i j : ℕ} (h : i + j + 2 < p) :
    (p : ℕ) ∣ ∑ k ∈ range p, k.choose i * k.choose (j + 1) := by
  have hp : p.Prime := Fact.out
  rw [← ZMod.natCast_eq_zero_iff]
  have hu : ((i.factorial * (j + 1).factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_mul, hp.dvd_factorial, hp.dvd_factorial]
    omega
  apply (mul_eq_zero.mp _).resolve_left hu
  set P : Polynomial (ZMod p) := descPochhammer (ZMod p) i * descPochhammer (ZMod p) (j + 1) with hP
  have h1 : ((i.factorial * (j + 1).factorial : ℕ) : ZMod p) * ((∑ k ∈ range p, k.choose i * k.choose (j + 1) : ℕ) : ZMod p)
      = ∑ k ∈ range p, P.eval ((k : ℕ) : ZMod p) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hP, Polynomial.eval_mul, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  have h2 : ∑ k ∈ range p, P.eval ((k : ℕ) : ZMod p) = ∑ x : ZMod p, P.eval x := by
    refine sum_bij (fun k _ => ((k : ℕ) : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at hab
      exact hab
    · intro b _
      exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), by simp⟩
  rw [h1, h2]
  have hd : P.natDegree < p - 1 := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [descPochhammer_natDegree, descPochhammer_natDegree]; omega
  simp only [Polynomial.eval_eq_sum_range]
  rw [sum_comm]
  refine sum_eq_zero fun l hl => ?_
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
  rw [ZMod.card]; rw [mem_range] at hl; omega

/-- The exponent in the formula for `(ab)^p` lies in the `(p-2)`-th power of the ideal, modulo `p`. -/
lemma f_kill (p : ℕ) [Fact p.Prime] (J : Ideal R) {r s : R} (hr : r - 1 ∈ J) (hs : s - 1 ∈ J) {u : M}
    (hu : (p : R) • u = 0) (hJ : ∀ c ∈ J ^ (p - 2), c • u = 0) : f p r s • u = 0 := by
  have h1 : ∀ k < p, r ^ k = ∑ i ∈ range p, (k.choose i : R) * (r - 1) ^ i := by
    intro k hk
    conv_lhs => rw [show r = (r - 1) + 1 by ring, add_pow]
    rw [sum_subset (range_mono (show k + 1 ≤ p by omega))]
    · refine sum_congr rfl fun i _ => by simp; ring
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp
  have h2 : ∀ k < p, N k s = ∑ j ∈ range p, (k.choose (j + 1) : R) * (s - 1) ^ j := by
    intro k hk
    have h3 := congrArg (Polynomial.aeval (s - 1)) (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) k)
    rw [Polynomial.aeval_comp] at h3
    simp only [map_sum, map_pow, Polynomial.aeval_X, map_add, map_mul, map_one, map_natCast, sub_add_cancel] at h3
    rw [N, h3, sum_subset (range_mono hk.le)]
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]; simp
  have h4 : f p r s = ∑ i ∈ range p, ∑ j ∈ range p,
      ((∑ k ∈ range p, k.choose i * k.choose (j + 1) : ℕ) : R) * ((r - 1) ^ i * (s - 1) ^ j) := by
    have : f p r s = ∑ k ∈ range p, ∑ i ∈ range p, ∑ j ∈ range p,
        ((k.choose i : R) * (k.choose (j + 1) : R)) * ((r - 1) ^ i * (s - 1) ^ j) := by
      refine sum_congr rfl fun k hk => ?_
      rw [h1 k (mem_range.mp hk), h2 k (mem_range.mp hk), sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [sum_mul]
  rw [h4, sum_smul]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_smul]
  refine sum_eq_zero fun j _ => ?_
  by_cases hij : i + j + 2 < p
  · obtain ⟨c, hc⟩ := f_mod p hij
    rw [hc]
    push_cast
    rw [show (p : R) * c * ((r - 1) ^ i * (s - 1) ^ j) = (c * ((r - 1) ^ i * (s - 1) ^ j)) * p by ring, mul_smul, hu,
      smul_zero]
  · refine hJ _ (Ideal.mul_mem_left _ _ ?_)
    have : (r - 1) ^ i * (s - 1) ^ j ∈ J ^ (i + j) := by
      rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hr _) (Ideal.pow_mem_pow hs _)
    exact Ideal.pow_le_pow_right (by omega) this

/-- Vandermonde: a polynomial of degree below `n ≤ p` with coefficients of order `p` that vanishes at
`0, ..., n-1` is zero. -/
lemma vand (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≤ p) (v : ℕ → M) (hv : ∀ k < n, (p : R) • v k = 0)
    (h : ∀ i < n, ∑ k ∈ range n, ((i : R) ^ k) • v k = 0) : ∀ k < n, v k = 0 := by
  intro k hk
  have hp : p.Prime := Fact.out
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => ((i : ℕ) : ℤ) with hV
  have h1 : V.det • v k = 0 := by
    have h2 : ∑ i : Fin n, V.adjugate ⟨k, hk⟩ i • ∑ l : Fin n, V i l • v l = V.det • v k := by
      have h3 : ∀ l : Fin n, ∑ i, V.adjugate ⟨k, hk⟩ i * V i l = if ⟨k, hk⟩ = l then V.det else 0 := by
        intro l
        have := congrFun (congrFun (Matrix.adjugate_mul V) ⟨k, hk⟩) l
        rw [Matrix.mul_apply] at this
        rw [this, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
      simp only [smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, h3, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]
    rw [← h2]
    refine sum_eq_zero fun i _ => ?_
    have h4 := h i i.2
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((i : ℕ) : R) ^ k • v k)] at h4
    have h5 : ∑ l : Fin n, V i l • v l = 0 := by
      rw [← h4]
      refine sum_congr rfl fun l _ => ?_
      rw [hV, Matrix.vandermonde_apply, ← Int.cast_smul_eq_zsmul R]; push_cast; rfl
    rw [h5, smul_zero]
  have h6 : IsCoprime (p : ℤ) V.det := by
    rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp), hV, Matrix.det_vandermonde]
    intro hd
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.mp hp) _).mp hd
    obtain ⟨j, hj, hij⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.mp hp) _).mp hi
    have h7 : i < j := mem_Ioi.mp hj
    have h8 : (i : ℕ) < j := h7
    have := Int.le_of_dvd (by omega) hij
    have := j.2
    omega
  obtain ⟨a, b, hab⟩ := h6
  have h9 : ((p : ℤ)) • v k = 0 := by
    have := hv k hk
    rw [← Int.cast_smul_eq_zsmul R]; push_cast; exact this
  calc v k = (a * p + b * V.det) • v k := by rw [hab, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, h9, h1, smul_zero, smul_zero, add_zero]


lemma coprime_cancel (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : ¬ p ∣ a) {m : M} (hp : (p : R) • m = 0)
    (h : (a : R) • m = 0) : m = 0 := by
  have h1 : IsCoprime (p : ℤ) (a : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr ha
  obtain ⟨c, d, hcd⟩ := h1
  have h2 : ((c * p + d * a : ℤ) : R) • m = 0 := by
    push_cast; rw [add_smul, mul_smul, mul_smul, hp, h, smul_zero, smul_zero, add_zero]
  rwa [hcd, Int.cast_one, one_smul] at h2

lemma pow_diff (J : Ideal R) {u v : R} (hu : u ∈ J) (hv : v ∈ J) (h : u - v ∈ J ^ 2) (n : ℕ) :
    u ^ n - v ^ n ∈ J ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u ^ (n + 1) - v ^ (n + 1) = u ^ n * (u - v) + (u ^ n - v ^ n) * v by ring]
    refine Ideal.add_mem _ ?_ ?_
    · rw [show n + 1 + 1 = n + 2 by ring, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu n) h
    · rw [pow_succ]; exact Ideal.mul_mem_mul ih hv

lemma pow_sub_one_mem (J : Ideal R) {x : R} (hx : x - 1 ∈ J) (i : ℕ) : x ^ i - 1 ∈ J := by
  obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one x i
  rw [hc]; exact Ideal.mul_mem_right _ _ hx

lemma pow_sub_lin_mem (J : Ideal R) {x : R} (hx : x - 1 ∈ J) (i : ℕ) :
    x ^ i - 1 - i * (x - 1) ∈ J ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : x ^ (i + 1) - 1 - ((i + 1 : ℕ) : R) * (x - 1) = (x ^ i - 1) * (x - 1) + (x ^ i - 1 - i * (x - 1)) := by
      push_cast; ring
    rw [this]
    refine Ideal.add_mem _ ?_ ih
    rw [pow_two]; exact Ideal.mul_mem_mul (pow_sub_one_mem J hx i) hx

lemma N_sub_mem (J : Ideal R) {x : R} (hx : x - 1 ∈ J) (i : ℕ) : N i x - i ∈ J := by
  have : N i x - i = ∑ j ∈ range i, (x ^ j - 1) := by simp [N, sum_sub_distrib]
  rw [this]; exact Ideal.sum_mem _ fun j _ => pow_sub_one_mem J hx j

lemma ann_pow (X Y : R) (n : ℕ) (m : M) (h : ∀ k ≤ n, (X ^ k * Y ^ (n - k)) • m = 0) :
    ∀ c ∈ (Ideal.span {X, Y}) ^ n, c • m = 0 := by
  induction n generalizing m with
  | zero =>
    intro c _
    have h1 : m = 0 := by simpa using h 0 le_rfl
    rw [h1, smul_zero]
  | succ n ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro r hr s hs
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hs
      have h1 : r • X • m = 0 := ih (X • m) (fun k hk => by
        have := h (k + 1) (by omega)
        rw [show n + 1 - (k + 1) = n - k by omega] at this
        rw [smul_smul, ← this]; congr 1; ring) r hr
      have h2 : r • Y • m = 0 := ih (Y • m) (fun k hk => by
        have := h k (by omega)
        rw [show n + 1 - k = (n - k) + 1 by omega] at this
        rw [smul_smul, ← this]; congr 1; ring) r hr
      rw [show r * (a * X + b * Y) = a * (r * X) + b * (r * Y) by ring, add_smul, mul_smul, mul_smul, mul_smul,
        mul_smul, h1, h2, smul_zero, smul_zero, add_zero]
    · intro a b ha hb; rw [add_smul, ha, hb, add_zero]

lemma expand (X Y : R) (i n : ℕ) (m : M) : (i * X + Y) ^ n • m =
    ∑ k ∈ range (n + 1), ((i : R) ^ k) • ((n.choose k : R) • (X ^ k * Y ^ (n - k)) • m) := by
  rw [add_pow, sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul]; congr 1; ring

/-- The elements `x^i y - 1` agree with `i (x - 1) + (y - 1)` modulo the square of the ideal. -/
lemma z_diff (x y : R) (i n : ℕ) : (x ^ i * y - 1) ^ n - (i * (x - 1) + (y - 1)) ^ n ∈
    (Ideal.span {x - 1, y - 1}) ^ (n + 1) := by
  set J := Ideal.span {x - 1, y - 1} with hJ
  have hx : x - 1 ∈ J := Ideal.subset_span (by simp)
  have hy : y - 1 ∈ J := Ideal.subset_span (by simp)
  have e : x ^ i * y - 1 - (i * (x - 1) + (y - 1)) = (x ^ i - 1) * (y - 1) + (x ^ i - 1 - i * (x - 1)) := by ring
  have h2 : x ^ i * y - 1 - (i * (x - 1) + (y - 1)) ∈ J ^ 2 := by
    rw [e]
    refine Ideal.add_mem _ ?_ (pow_sub_lin_mem J hx i)
    rw [pow_two]; exact Ideal.mul_mem_mul (pow_sub_one_mem J hx i) hy
  have h3 : (i : R) * (x - 1) + (y - 1) ∈ J := Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) hy
  refine pow_diff J ?_ h3 h2 n
  have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero h2) h3
  simpa using this

/-- On elements of order `p` the `(p-1)`-th power of the ideal acts as zero. -/
lemma top_kill (p : ℕ) [Fact p.Prime] (x y : R)
    (hN : ∀ (i j : ℕ) (u : M), N p (x ^ i * y ^ j) • u = 0 ↔ (p : R) • u = 0) (m : M) (hm : (p : R) • m = 0) :
    ∀ c ∈ (Ideal.span {x - 1, y - 1}) ^ (p - 1), c • m = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  set J := Ideal.span {x - 1, y - 1} with hJ
  have hz : ∀ (i j : ℕ) (m : M), (p : R) • m = 0 → (x ^ i * y ^ j - 1) ^ (p - 1) • m = 0 := by
    intro i j m hm
    rw [← N_tors p _ hm]; exact (hN i j m).mpr hm
  have stepA : ∀ m : M, (p : R) • m = 0 → (∀ c ∈ J ^ p, c • m = 0) → ∀ c ∈ J ^ (p - 1), c • m = 0 := by
    intro m hm hc
    refine ann_pow _ _ _ m fun k hk => ?_
    have ht : ∀ r : R, (p : R) • r • m = 0 := fun r => by rw [smul_comm, hm, smul_zero]
    have h1 := vand (R := R) p p le_rfl
      (fun k => (((p - 1).choose k : ℕ) : R) • ((x - 1) ^ k * (y - 1) ^ (p - 1 - k)) • m)
      (fun k _ => by rw [smul_comm (p : R), ht, smul_zero]) (fun i _ => by
        have h2 := expand (x - 1) (y - 1) i (p - 1) m
        rw [show p - 1 + 1 = p by omega] at h2
        rw [← h2]
        have h3 := hc _ (by have := z_diff x y i (p - 1); rwa [show p - 1 + 1 = p by omega] at this)
        rw [sub_smul] at h3
        have h4 := hz i 1 m hm
        rw [pow_one] at h4
        rw [h4, zero_sub, neg_eq_zero] at h3
        exact h3) k (by omega)
    refine coprime_cancel (R := R) p ?_ (ht _) h1
    intro hd
    have h4 := Nat.choose_mul_factorial_mul_factorial hk
    have h5 : p ∣ (p - 1).factorial := by rw [← h4, mul_assoc]; exact Dvd.dvd.mul_right hd _
    rw [hp.dvd_factorial] at h5; omega
  have stepB : ∀ (d : ℕ) (m : M), (p : R) • m = 0 → (∀ c ∈ J ^ (p - 1 + d), c • m = 0) →
      ∀ c ∈ J ^ (p - 1), c • m = 0 := by
    intro d
    induction d with
    | zero => intro m _ h; simpa using h
    | succ d ih =>
      intro m hm hc
      refine ih m hm fun c hc' => ?_
      rw [pow_add] at hc'
      refine Submodule.mul_induction_on hc' ?_ ?_
      · intro r hr s hs
        rw [mul_smul]
        refine stepA (s • m) (by rw [smul_comm, hm, smul_zero]) (fun c hc'' => ?_) r hr
        rw [smul_smul]
        refine hc _ ?_
        rw [show p - 1 + (d + 1) = p + d by omega, pow_add]
        exact Ideal.mul_mem_mul hc'' hs
      · intro a b ha hb; rw [add_smul, ha, hb, add_zero]
  refine stepB (p - 1) m hm (ann_pow _ _ _ m fun k hk => ?_)
  rcases le_or_gt (p - 1) k with h | h
  · have h1 := hz 1 0 m hm
    simp only [pow_one, pow_zero, mul_one] at h1
    rw [show (x - 1) ^ k * (y - 1) ^ (p - 1 + (p - 1) - k) =
      ((x - 1) ^ (k - (p - 1)) * (y - 1) ^ (p - 1 + (p - 1) - k)) * (x - 1) ^ (p - 1) by
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h], mul_smul, h1, smul_zero]
  · have h1 := hz 0 1 m hm
    simp only [pow_one, pow_zero, one_mul] at h1
    rw [show (x - 1) ^ k * (y - 1) ^ (p - 1 + (p - 1) - k) =
      ((x - 1) ^ k * (y - 1) ^ (p - 1 - k)) * (y - 1) ^ (p - 1) by
        rw [mul_assoc, ← pow_add]; congr 2; omega, mul_smul, h1, smul_zero]

/-- The module part of the metabelian case. -/
lemma module_part (p : ℕ) [Fact p.Prime] (x y : R)
    (hN : ∀ (i j : ℕ) (u : M), N p (x ^ i * y ^ j) • u = 0 ↔ (p : R) • u = 0) (w : M) (ε : R)
    (hβ : (p : R) • N p x • w = 0) (hα : (p : R) • (ε * N p y) • w = 0)
    (h : ∀ i : ℕ, (x ^ i * y - 1) ^ (p - 2) • (x ^ i • N p x • w + N i x • (ε * N p y) • w) = 0)
    {r s : R} (hr : r - 1 ∈ Ideal.span {x - 1, y - 1}) (hs : s - 1 ∈ Ideal.span {x - 1, y - 1}) :
    (p : R) • f p r s • w = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  set J := Ideal.span {x - 1, y - 1} with hJ
  have hx : x - 1 ∈ J := Ideal.subset_span (by simp)
  have hy : y - 1 ∈ J := Ideal.subset_span (by simp)
  set β := N p x • w with hβd
  set α := (ε * N p y) • w with hαd
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hq2 : p - 2 = q := by omega
  have hq1 : p - 1 = q + 1 := by omega
  rw [hq2] at h
  have tk := fun m hm c hc => top_kill p x y hN m hm c (by rwa [hq1])
  have Nx : ∀ u : M, N p x • u = 0 → (p : R) • u = 0 := fun u hu => (hN 1 0 u).mp (by simpa using hu)
  have Ny : ∀ u : M, (p : R) • u = 0 → N p y • u = 0 := fun u hu => by simpa using (hN 0 1 u).mpr hu
  have lin : ∀ i : ℕ, (i * (x - 1) + (y - 1)) ^ q • (β + (i : R) • α) = 0 := by
    intro i
    have ht : (p : R) • (β + (i : R) • α) = 0 := by rw [smul_add, hβ, smul_comm, hα, smul_zero, add_zero]
    have h1 := tk _ ht _ (z_diff x y i q)
    have hz : x ^ i * y - 1 ∈ J := by
      rw [show x ^ i * y - 1 = (x ^ i - 1) * y + (y - 1) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (pow_sub_one_mem J hx i)) hy
    have h2 := tk β hβ ((x ^ i * y - 1) ^ q * (x ^ i - 1))
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hz q) (pow_sub_one_mem J hx i))
    have h3 := tk α hα ((x ^ i * y - 1) ^ q * (N i x - i))
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hz q) (N_sub_mem J hx i))
    have h4 := h i
    rw [sub_smul, sub_eq_zero] at h1
    rw [← h1]
    simp only [mul_smul, sub_smul, smul_sub, smul_add, one_smul] at h2 h3 h4 ⊢
    rw [sub_eq_zero] at h2 h3
    rw [← h2, ← h3]; exact h4
  set v : ℕ → M := fun k => ((q.choose k : ℕ) : R) • ((x - 1) ^ k * (y - 1) ^ (q - k)) • β +
    (if k = 0 then 0 else ((q.choose (k - 1) : ℕ) : R) • ((x - 1) ^ (k - 1) * (y - 1) ^ (q - (k - 1))) • α) with hv
  have vz : ∀ k < p, v k = 0 := by
    refine vand (R := R) p p le_rfl v (fun k _ => ?_) fun i _ => ?_
    · have hb : ∀ r : R, (p : R) • r • β = 0 := fun r => by rw [smul_comm, hβ, smul_zero]
      have ha : ∀ r : R, (p : R) • r • α = 0 := fun r => by rw [smul_comm, hα, smul_zero]
      simp only [hv, smul_add]
      split_ifs
      · rw [smul_smul, smul_smul, mul_assoc, mul_smul, hb, smul_zero, add_zero]
      · rw [← mul_smul _ _ β, hb, ← mul_smul _ _ α, ha, add_zero]
    · rw [← lin i, smul_add, expand, smul_comm _ (i : R) α, expand]
      simp only [hv, smul_add, sum_add_distrib]
      congr 1
      · rw [hq, sum_range_succ, Nat.choose_succ_self]; simp
      · rw [hq, sum_range_succ', smul_sum]
        simp only [if_true, smul_zero, add_zero, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        refine sum_congr rfl fun k _ => ?_
        rw [smul_smul (i : R), pow_succ']
  have hu : (p : R) • (p : R) • w = 0 := by
    apply Nx; rw [smul_comm]; exact hβ
  have key : ∀ k ≤ q, (p : R) • ((x - 1) ^ k * (y - 1) ^ (q - k)) • w = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      apply Nx
      have h1 := vz 0 (by omega)
      simp only [hv, Nat.choose_zero_right, Nat.cast_one, one_smul, if_true, add_zero] at h1
      rw [smul_comm]; exact h1
    | succ k ih =>
      intro hk
      apply Nx
      have h1 := vz (k + 1) (by omega)
      have h2 := Ny _ (ih (by omega))
      have h3 : ((x - 1) ^ k * (y - 1) ^ (q - k)) • α = 0 := by
        rw [hαd, smul_comm, mul_smul, h2, smul_zero]
      simp only [hv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, h3, smul_zero, add_zero] at h1
      rw [smul_comm]
      refine coprime_cancel (R := R) p ?_ (by rw [smul_comm, hβ, smul_zero]) h1
      intro hd
      have h4 := Nat.choose_mul_factorial_mul_factorial hk
      have h5 : p ∣ q.factorial := by rw [← h4, mul_assoc]; exact Dvd.dvd.mul_right hd _
      rw [hp.dvd_factorial] at h5; omega
  rw [smul_comm]
  refine f_kill p J hr hs hu ?_
  rw [hq2]
  refine ann_pow _ _ _ _ fun k hk => ?_
  rw [smul_comm]; exact key k hk


/-! ### The group part -/

section abstract_group
variable {G : Type*} [Group G] (σ : G →* R) (ι : M → G) (k : G → G → M)

lemma io_zero (hadd : ∀ u v, ι (u + v) = ι u * ι v) : ι 0 = 1 := by
  have := hadd 0 0; rw [add_zero] at this; exact left_eq_mul.mp this

lemma io_mul (hadd : ∀ u v, ι (u + v) = ι u * ι v) (hσ : ∀ g u, ι (σ g • u) = g * ι u * g⁻¹) (n : ℕ) (g : G)
    (u : M) : (ι u * g) ^ n = ι (N n (σ g) • u) * g ^ n := by
  induction n with
  | zero => simp [N, io_zero ι hadd]
  | succ n ih =>
    have e : N (n + 1) (σ g) = 1 + σ g * N n (σ g) := by rw [N, geom_sum_succ, N]; ring
    rw [pow_succ', ih, e, add_smul, one_smul, mul_smul, hadd, hσ, pow_succ']
    group

lemma comm_pow (hinj : Function.Injective ι) (hadd : ∀ u v, ι (u + v) = ι u * ι v)
    (hσ : ∀ g u, ι (σ g • u) = g * ι u * g⁻¹) (hk : ∀ g h, ι (k g h) = g * h * g⁻¹ * h⁻¹) (n : ℕ) (b a : G) :
    k (b ^ n) a = N n (σ b) • k b a := by
  induction n with
  | zero => apply hinj; rw [hk]; simp [N, io_zero ι hadd]
  | succ n ih =>
    have e : N (n + 1) (σ b) = σ b * N n (σ b) + 1 := by rw [N, geom_sum_succ, N]
    apply hinj
    rw [e, add_smul, one_smul, mul_smul, ← ih, hadd, hσ, hk, hk, hk, pow_succ']
    group

lemma prod_pow (hinj : Function.Injective ι) (hadd : ∀ u v, ι (u + v) = ι u * ι v)
    (hσ : ∀ g u, ι (σ g • u) = g * ι u * g⁻¹) (hk : ∀ g h, ι (k g h) = g * h * g⁻¹ * h⁻¹) (n : ℕ) (a b : G) :
    (a * b) ^ n = ι (f n (σ a) (σ b) • k b a) * a ^ n * b ^ n := by
  induction n with
  | zero => simp [f, io_zero ι hadd]
  | succ n ih =>
    have e : f (n + 1) (σ a) (σ b) = f n (σ a) (σ b) + σ (a ^ n) * N n (σ b) := by
      rw [f, sum_range_succ, map_pow]; rfl
    rw [pow_succ, ih, e, add_smul, mul_smul, ← comm_pow σ ι k hinj hadd hσ hk, hadd, hσ, hk, pow_succ, pow_succ]
    group

theorem abs_step (p : ℕ) [Fact p.Prime] (hinj : Function.Injective ι) (hadd : ∀ u v, ι (u + v) = ι u * ι v)
    (hσ : ∀ g u, ι (σ g • u) = g * ι u * g⁻¹) (hk : ∀ g h, ι (k g h) = g * h * g⁻¹ * h⁻¹)
    (hs : SemiAbelian G p) (a b : G) : ((a * b) ^ p) ^ p = 1 ↔ (a ^ p * b ^ p) ^ p = 1 := by
  have h0 := io_zero ι hadd
  have hp2 := (Fact.out : p.Prime).two_le
  -- elements with trivial `p`-th power form a normal subgroup
  have om : ∀ {x y : G}, x ^ p = 1 → y ^ p = 1 → (x * y) ^ p = 1 := fun hx hy =>
    (hs _ _).mpr (by rw [hx, hy, one_mul])
  have oi : ∀ {x : G}, x ^ p = 1 → x⁻¹ ^ p = 1 := fun hx => by rw [inv_pow, hx, inv_one]
  have oc : ∀ (g : G) {x : G}, x ^ p = 1 → (g * x * g⁻¹) ^ p = 1 := fun g x hx => by
    rw [conj_pow, hx, mul_one, mul_inv_cancel]
  have ip : ∀ u : M, ι ((p : R) • u) = ι u ^ p := by
    intro u
    have := io_mul σ ι hadd hσ p 1 u
    rw [mul_one, one_pow, mul_one, map_one] at this
    rw [this]; congr 2; simp [N]
  have it : ∀ u : M, (p : R) • u = 0 ↔ ι u ^ p = 1 := fun u => by
    rw [← ip, ← h0]; exact hinj.eq_iff.symm
  have hN : ∀ (g : G) (u : M), N p (σ g) • u = 0 ↔ (p : R) • u = 0 := by
    intro g u
    rw [it]
    have h1 := hs (ι u * g) g⁻¹
    rw [mul_inv_cancel_right, io_mul σ ι hadd hσ, inv_pow, mul_inv_cancel_right] at h1
    rw [h1, ← h0]; exact hinj.eq_iff.symm
  -- `p`-th powers act trivially on elements of order `p`
  have tr : ∀ (g : G) (u : M), (p : R) • u = 0 → σ (g ^ p) • u = u := by
    intro g u hu
    have h1 : σ (g ^ p) - 1 = (σ g - 1) * N p (σ g) := by rw [map_pow, N, mul_geom_sum]
    have h2 : (σ (g ^ p) - 1) • u = 0 := by rw [h1, mul_smul, (hN g u).mpr hu, smul_zero]
    rwa [sub_smul, one_smul, sub_eq_zero] at h2
  have kt : ∀ (g t : G), t ^ p = 1 → (p : R) • k g t = 0 := by
    intro g t ht
    rw [it, hk]; exact om (oc g ht) (oi ht)
  -- the key relation
  have rel : ∀ (g t : G), t ^ p = 1 → (∀ u : M, (p : R) • u = 0 → σ t • u = u) →
      (σ g - 1) ^ (p - 2) • k g t = 0 := by
    intro g t ht htr
    have h1 := kt g t ht
    rw [← f_tors p (σ t) (σ g) h1 (htr _ h1)]
    have h2 := hs (t * g) g⁻¹
    rw [mul_inv_cancel_right] at h2
    have h3 := h2.mp ht
    rw [prod_pow σ ι k hinj hadd hσ hk, ht, mul_one, inv_pow, mul_inv_cancel_right] at h3
    exact hinj (by rw [h3, h0])
  have kmul : ∀ g h t : G, k (g * h) t = σ g • k h t + k g t := by
    intro g h t; apply hinj; rw [hadd, hσ, hk, hk, hk]; group
  -- the conclusion follows once the commutator part has order `p`
  have fin : (p : R) • f p (σ a) (σ b) • k b a = 0 →
      (((a * b) ^ p) ^ p = 1 ↔ (a ^ p * b ^ p) ^ p = 1) := by
    intro h
    rw [it] at h
    rw [prod_pow σ ι k hinj hadd hσ hk p a b, mul_assoc]
    constructor
    · intro h1
      have := om (oi h) h1
      rwa [inv_mul_cancel_left] at this
    · exact om h
  have hNij : ∀ (x y : G) (i j : ℕ) (u : M), N p (σ x ^ i * σ y ^ j) • u = 0 ↔ (p : R) • u = 0 := by
    intro x y i j u
    rw [← map_pow, ← map_pow, ← map_mul]; exact hN _ _
  by_cases hc : ((a * b) ^ p) ^ p = 1 ∨ (a ^ p * b ^ p) ^ p = 1
  swap
  · push Not at hc; exact iff_of_false hc.1 hc.2
  have kneg : ∀ g h : G, k g h = -k h g := by
    intro g h
    rw [eq_neg_iff_add_eq_zero]; apply hinj; rw [hadd, hk, hk, h0]; group
  have kpow : ∀ (n : ℕ) (g h : G), k h (g ^ n) = N n (σ g) • k h g := by
    intro n g h
    rw [kneg, comm_pow σ ι k hinj hadd hσ hk, kneg h g, smul_neg]
  apply fin
  rcases hc with hc | hc
  · -- `t = c ^ p` with `c = a * b`
    set c := a * b with hcd
    have e1 : k b a = k b c := by
      apply hinj; rw [hk, hk, hcd]; group
    have e2 : σ a - 1 ∈ Ideal.span {σ c - 1, σ b - 1} :=
      Ideal.mem_span_pair.mpr ⟨1, -σ a, by rw [hcd, map_mul]; ring⟩
    rw [e1]
    refine module_part p (σ c) (σ b) (hNij c b) (k b c) 0 ?_ (by simp) ?_ e2 (Ideal.subset_span (by simp))
    · rw [← kpow]; exact kt b _ hc
    · intro i
      have h1 := rel (c ^ i * b) (c ^ p) hc (tr c)
      have h2 : k (c ^ i) (c ^ p) = 0 := by
        apply hinj; rw [hk, h0]
        rw [← pow_add, add_comm, pow_add]; group
      rw [kmul, h2, add_zero, kpow, map_mul, map_pow] at h1
      rw [zero_mul, zero_smul, smul_zero, add_zero]; exact h1
  · set t := a ^ p * b ^ p with htd
    have htr : ∀ u : M, (p : R) • u = 0 → σ t • u = u := by
      intro u hu; rw [htd, map_mul, mul_smul, tr b u hu, tr a u hu]
    have e1 : k b t = N p (σ a) • k b a := by
      rw [← kpow]; apply hinj; rw [hk, hk, htd, mul_inv_rev]
      have : b * (a ^ p * b ^ p) * b⁻¹ = b * a ^ p * b⁻¹ * b ^ p := by
        have : b ^ p * b⁻¹ = b⁻¹ * b ^ p := ((Commute.refl b).inv_left.pow_right p).eq.symm
        simp only [mul_assoc, this]
      rw [this]; group
    have e2 : k a t = ((-1) * N p (σ b)) • k b a := by
      have h1 : σ (a⁻¹ ^ p) • k a t = k a (b ^ p) := by
        apply hinj; rw [hσ, hk, hk, htd, mul_inv_rev, inv_pow, inv_inv]
        have h2 : (a ^ p)⁻¹ * a = a * (a ^ p)⁻¹ := ((Commute.refl a).pow_left p).inv_left.eq
        have : (a ^ p)⁻¹ * (a * (a ^ p * b ^ p) * a⁻¹ * ((b ^ p)⁻¹ * (a ^ p)⁻¹)) * a ^ p =
          ((a ^ p)⁻¹ * a) * a ^ p * b ^ p * a⁻¹ * (b ^ p)⁻¹ := by group
        rw [this, h2]; group
      rw [tr a⁻¹ _ (kt a t hc)] at h1
      rw [h1, kpow, kneg a b, mul_smul, smul_neg, neg_one_smul]
    refine module_part p (σ a) (σ b) (hNij a b) (k b a) (-1) ?_ ?_ ?_ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp))
    · rw [← e1]; exact kt b _ hc
    · rw [← e2]; exact kt a _ hc
    · intro i
      have h1 := rel (a ^ i * b) t hc htr
      rw [kmul, comm_pow σ ι k hinj hadd hσ hk, map_mul, map_pow, e1, e2] at h1
      exact h1
end abstract_group

/-- The conjugation action on the commutator subgroup, written additively. -/
def rho (G : Type*) [Group G] : G →* AddMonoid.End (Additive (commutator G)) where
  toFun g := MonoidHom.toAdditive (MulAut.conjNormal g : MulAut (commutator G)).toMonoidHom
  map_one' := by
    apply AddMonoidHom.ext; intro u; rw [map_one]; rfl
  map_mul' g h := by
    apply AddMonoidHom.ext; intro u; rw [map_mul]; rfl

theorem step {G : Type*} [Group G] (hm : derivedSeries G 2 = ⊥) (p : ℕ) (hp : p.Prime)
    (hs : SemiAbelian G p) (a b : G) : ((a * b) ^ p) ^ p = 1 ↔ (a ^ p * b ^ p) ^ p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u := by
    have h1 : ⁅commutator G, commutator G⁆ = ⊥ := hm
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h1
    intro u hu v hv
    exact (Subgroup.mem_centralizer_iff.mp (h1 hu) v hv).symm
  letI : CommGroup (commutator G) := { (inferInstance : Group (commutator G)) with
    mul_comm := fun u v => Subtype.ext (hc u u.2 v v.2) }
  let E := AddMonoid.End (Additive (commutator G))
  have hv : ∀ (g : G) (u : Additive (commutator G)),
      (((rho G g u : Additive (commutator G)).toMul : commutator G) : G) = g * (u.toMul : G) * g⁻¹ := fun g u =>
    MulAut.conjNormal_apply g u.toMul
  have hcomm : ∀ x ∈ Set.range (rho G), ∀ y ∈ Set.range (rho G), x * y = y * x := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [← map_mul, ← map_mul]
    apply AddMonoidHom.ext
    intro u
    apply Additive.toMul.injective
    apply Subtype.ext
    refine (hv (g * h) u).trans (Eq.trans ?_ (hv (h * g) u).symm)
    have h1 : (h * g)⁻¹ * (g * h) ∈ commutator G := by
      have : (h * g)⁻¹ * (g * h) = ⁅g⁻¹, h⁻¹⁆ := by rw [commutatorElement_def]; group
      rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h2 := hc _ h1 _ u.toMul.2
    calc g * h * (u.toMul : G) * (g * h)⁻¹ = h * g * ((h * g)⁻¹ * (g * h) * (u.toMul : G)) * (g * h)⁻¹ := by group
      _ = h * g * (u.toMul : G) * (h * g)⁻¹ := by rw [h2]; group
  let S : Subring E := Subring.closure (Set.range (rho G))
  letI : CommRing S := Subring.closureCommRingOfComm hcomm
  letI : Module S (Additive (commutator G)) := inferInstanceAs (Module (Subring.closure (Set.range (rho G))) _)
  let σ : G →* S :=
    { toFun := fun g => ⟨rho G g, Subring.subset_closure ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one (rho G))
      map_mul' := fun g h => Subtype.ext (map_mul (rho G) g h) }
  let ι : Additive (commutator G) → G := fun u => (u.toMul : G)
  let k : G → G → Additive (commutator G) := fun g h =>
    Additive.ofMul ⟨g * h * g⁻¹ * h⁻¹, by
      rw [← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  exact abs_step σ ι k p (fun u v h => Additive.toMul.injective (Subtype.ext h)) (fun _ _ => rfl)
    (fun g u => hv g u) (fun _ _ => rfl) hs a b

theorem meta_all (p : ℕ) (hp : p.Prime) (i : ℕ) : ∀ (G : Type*) [Group G], derivedSeries G 2 = ⊥ →
    SemiAbelian G p → SemiAbelian G (p ^ i) := by
  induction i with
  | zero => intro G _ _ _ a b; simp
  | succ i ih =>
    intro G _ hm hs a b
    have om : ∀ {x y : G}, x ^ p = 1 → y ^ p = 1 → (x * y) ^ p = 1 := fun hx hy =>
      (hs _ _).mpr (by rw [hx, hy, one_mul])
    let Ω : Subgroup G :=
      { carrier := {x | x ^ p = 1}
        mul_mem' := fun hx hy => om hx hy
        one_mem' := one_pow p
        inv_mem' := fun {x} hx => by
          change x⁻¹ ^ p = 1
          rw [inv_pow, (show x ^ p = 1 from hx), inv_one] }
    have hΩ : ∀ x, x ∈ Ω ↔ x ^ p = 1 := fun x => Iff.rfl
    haveI : Ω.Normal := ⟨fun x hx g => by
      rw [hΩ] at hx ⊢; rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
    have hq : ∀ x : G, (x : G ⧸ Ω) = 1 ↔ x ^ p = 1 := fun x => QuotientGroup.eq_one_iff x
    have hm' : derivedSeries (G ⧸ Ω) 2 = ⊥ := by
      rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective Ω), hm, Subgroup.map_bot]
    have hs' : SemiAbelian (G ⧸ Ω) p := by
      intro x y
      induction x using QuotientGroup.induction_on with | _ x =>
      induction y using QuotientGroup.induction_on with | _ y =>
      have h1 := (hq ((x * y) ^ p)).trans ((step hm p hp hs x y).trans (hq (x ^ p * y ^ p)).symm)
      exact h1
    have h1 := ih (G ⧸ Ω) hm' hs' (a : G ⧸ Ω) (b : G ⧸ Ω)
    have h2 : ((a * b) ^ p ^ i) ^ p = 1 ↔ (a ^ p ^ i * b ^ p ^ i) ^ p = 1 :=
      (hq _).symm.trans (h1.trans (hq (a ^ p ^ i * b ^ p ^ i)))
    rw [pow_succ, pow_mul, pow_mul, pow_mul, h2]
    exact hs _ _


/-- One step for the prime 2, in an arbitrary group. -/
theorem step_two {G : Type*} [Group G] (hs : SemiAbelian G 2) (a b : G) :
    ((a * b) ^ 2) ^ 2 = 1 ↔ (a ^ 2 * b ^ 2) ^ 2 = 1 := by
  have cen : ∀ t g : G, t ^ 2 = 1 → t * g * t = g := by
    intro t g ht
    have h1 := (hs (t * g) g⁻¹).mp (by rw [mul_inv_cancel_right]; exact ht)
    rw [inv_pow, mul_inv_eq_one, pow_two, pow_two, ← mul_assoc] at h1
    exact mul_right_cancel h1
  have e1 : a ^ 2 * b ^ 2 = (a * b) * (b⁻¹ * (a * b) * b) := by simp only [pow_two]; group
  have e2 : (b⁻¹ * (a * b) * b) ^ 2 = b⁻¹ * (a * b) ^ 2 * b := by
    simp only [pow_two]; group
  rw [e1]
  generalize a * b = c at *
  constructor
  · intro h
    apply (hs _ _).mpr
    rw [e2]
    have h2 : c ^ 2 * b = b * c ^ 2 := by
      have h3 := cen (c ^ 2) b h
      calc c ^ 2 * b = c ^ 2 * b * (c ^ 2) ^ 2 := by rw [h, mul_one]
        _ = c ^ 2 * b * c ^ 2 * c ^ 2 := by rw [pow_two (c ^ 2), ← mul_assoc]
        _ = b * c ^ 2 := by rw [h3]
    rw [mul_assoc b⁻¹, h2, inv_mul_cancel_left, ← pow_two, h]
  · intro h
    have h1 := (hs _ _).mp h
    rw [e2] at h1
    have h2 : (b * c ^ 2) ^ 2 * b⁻¹ ^ 2 = 1 := by
      have h3 : b⁻¹ * c ^ 2 * b = (c ^ 2)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
      calc (b * c ^ 2) ^ 2 * b⁻¹ ^ 2 = b * (b * (b⁻¹ * c ^ 2 * b)) * c ^ 2 * b⁻¹ ^ 2 := by
            simp only [pow_two]; group
        _ = 1 := by rw [h3]; group
    have h4 := (hs _ _).mpr h2
    rw [conj_pow, mul_inv_eq_one] at h4
    exact mul_left_cancel (h4.trans (mul_one b).symm)

theorem two_all (i : ℕ) : ∀ (G : Type*) [Group G], SemiAbelian G 2 → SemiAbelian G (2 ^ i) := by
  induction i with
  | zero => intro G _ _ a b; simp
  | succ i ih =>
    intro G _ hs a b
    let Ω : Subgroup G :=
      { carrier := {x | x ^ 2 = 1}
        mul_mem' := fun {x y} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) =>
          (hs _ _).mpr (by rw [hx, hy, one_mul])
        one_mem' := one_pow 2
        inv_mem' := fun {x} hx => by
          change x⁻¹ ^ 2 = 1
          rw [inv_pow, (show x ^ 2 = 1 from hx), inv_one] }
    have hΩ : ∀ x, x ∈ Ω ↔ x ^ 2 = 1 := fun x => Iff.rfl
    haveI : Ω.Normal := ⟨fun x hx g => by
      rw [hΩ] at hx ⊢; rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
    have hq : ∀ x : G, (x : G ⧸ Ω) = 1 ↔ x ^ 2 = 1 := fun x => QuotientGroup.eq_one_iff x
    have hs' : SemiAbelian (G ⧸ Ω) 2 := by
      intro x y
      induction x using QuotientGroup.induction_on with | _ x =>
      induction y using QuotientGroup.induction_on with | _ y =>
      have h1 := (hq ((x * y) ^ 2)).trans ((step_two hs x y).trans (hq (x ^ 2 * y ^ 2)).symm)
      exact h1
    have h1 := ih (G ⧸ Ω) hs' (a : G ⧸ Ω) (b : G ⧸ Ω)
    have h2 : ((a * b) ^ 2 ^ i) ^ 2 = 1 ↔ (a ^ 2 ^ i * b ^ 2 ^ i) ^ 2 = 1 :=
      (hq _).symm.trans (h1.trans (hq (a ^ 2 ^ i * b ^ 2 ^ i)))
    rw [pow_succ, pow_mul, pow_mul, pow_mul, h2]
    exact hs _ _


end OMA.MET


theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17454_c2.main :=
  ⟨⟨OMA.SPA.G, inferInstance, inferInstance, OMA.SPA.pgroup, OMA.SPA.semi3, OMA.SPA.not_semi9⟩,
    fun G _ p hp hm hs i => OMA.MET.meta_all p hp i G hm hs, fun G _ hs i => OMA.MET.two_all i G hs⟩
