import OMAStatements.S_mo_26358

/-!
There is no rainbow-cascade coloring with 211 colors.

The reduction from colorings to cyclic logarithms follows Wang and Wang,
*Obstructions to coloring arithmetic graphs*, Theorem 3.1 and Corollary 3.3
(https://arxiv.org/abs/2609.15081). Blackburn and McKee reported the finite
logarithm obstruction in *Constructing k-radius sequences*, Section 9.3
(https://doi.org/10.1090/S0025-5718-2011-02510-X).

The finite search needs only labels whose prime factors are at most 41.
After normalizing the logarithm of 2 to 1, doubling a label increments its
residue by 1. Accordingly the search groups these labels into consecutive
runs of residues. The checked branches cover every value of the logarithm of 3.

Credit: @wtho704
-/

open Nat renaming shiftRight → sr, shiftLeft → sl, land → bn, lor → bo, testBit_two_pow_sub_one → lb, testBit_shiftRight → bR, testBit_shiftLeft → bL, testBit_and → ba, testBit_or → br, eq_of_beq_eq_true → eb, pow_le_pow_right → pR, mod_eq_of_lt → ml, testBit_lt_two_pow → bl, shiftLeft_eq' → se, beq → sn, and_two_pow_sub_one_eq_mod → lm
open Module.End renaming mul_apply → co
open List renaming mem_cons_of_mem → mt, mem_cons_self → mh
open Set renaming InjOn → Inj, Icc → ic
open Function renaming Injective → iF
open ZMod renaming val_lt → vl
open Bool renaming and_eq_true → aT, cond_false → iN, cond_true → iT
open MonoidAlgebra renaming of → em

open scoped BigOperators
open Finset Polynomial

namespace OMA.RainbowCascade
-- E and B denote an entry and a batch. T is the search state.
-- G reads a residue, W writes it and F forces the label of an integer.
-- LM and SM are the linear and shifted masks. TR relates the state to
-- the labels, XL extends them, and EC extends the verified range.

def mu {q : ℕ} (i : Fin q) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩

def dil (R : Type*) [CommSemiring R] : ℕ+ →* Module.End R (ℕ+ → R) where
  toFun a :=
    { toFun := λ f b ↦ f (b * a)
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext b
    change f (b * 1) = f b
    rw [mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    funext x
    change f (x * (a * b)) = f (x * a * b)
    rw [mul_assoc]

noncomputable def act (R : Type*) [CommSemiring R] :
    MonoidAlgebra R ℕ+ →ₐ[R] Module.End R (ℕ+ → R) :=
  MonoidAlgebra.lift R (Module.End R (ℕ+ → R)) ℕ+ (dil R)

noncomputable def ti (R : Type*) [CommSemiring R] (q : ℕ) : MonoidAlgebra R ℕ+ :=
  ∑ i : Fin q, em R ℕ+ (mu i)

@[simp] private lemma act_of (R : Type*) [CommSemiring R] (a : ℕ+) (f : ℕ+ → R) (b : ℕ+) :
    act R (em R ℕ+ a) f b = f (b * a) := by
  rw [act, MonoidAlgebra.lift_of]
  rfl

@[simp] private lemma act_tile {R : Type*} [CommSemiring R] (q : ℕ) (f : ℕ+ → R) (b : ℕ+) :
    act R (ti R q) f b = ∑ i : Fin q, f (b * mu i) := by
  simp only [ti, map_sum, LinearMap.sum_apply, Finset.sum_apply, act_of]

lemma iS {R : Type*} [CommSemiring R] {q : ℕ} (c : ℕ+ → Fin q)
    (hc : ∀ a, iF λ i : Fin q => c (a * mu i)) (a : ℕ+) (j : Fin q) :
    (∑ i : Fin q, if c (a * mu i) = j then (1 : R) else 0) = 1 := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hc a))
  change (∑ i : Fin q, if e i = j then (1 : R) else 0) = 1
  exact (Equiv.sum_comp e (λ k ↦ if k = j then (1 : R) else 0)).trans (by simp)

lemma cP {q : ℕ} [Fact q.Prime] (c : ℕ+ → Fin q)
    (hc : ∀ a, iF λ i : Fin q => c (a * mu i)) :
    ∀ (a : ℕ+) (i : Fin q), c (a * mu i ^ q) = c a := by
  have hAlg : iF (algebraMap (ZMod q) (MonoidAlgebra (ZMod q) ℕ+)) := by
    intro u v h
    have he := congrArg (λ f : MonoidAlgebra (ZMod q) ℕ+ => f.coeff 1) h
    simpa [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_apply] using he
  have : ExpChar (MonoidAlgebra (ZMod q) ℕ+) q :=
    expChar_of_injective_algebraMap hAlg q
  intro a i
  let indicator (b : ℕ+) : ZMod q := if c b = c a then 1 else 0
  let S := act (ZMod q) (ti (ZMod q) q)
  have hS : S indicator = λ _ ↦ 1 := by
    funext b
    simpa [S, indicator] using (iS (R := ZMod q) c hc b (c a))
  have hconst : S (λ _ ↦ 1) = 0 := by
    funext b
    simp [S]
  have hpow : S ^ q = S ^ (q - 2) * (S * S) := by
    rw [← pow_two, ← pow_add, Nat.sub_add_cancel (Fact.out : Nat.Prime q).two_le]
  have hkill : (S ^ q) indicator = 0 := by
    rw [hpow, co, co, hS, hconst, map_zero]
  have hsum : (∑ k : Fin q, indicator (a * mu k ^ q)) = 0 := by
    have hv := congrFun hkill a
    change ((act (ZMod q) (ti (ZMod q) q)) ^ q) indicator a = 0 at hv
    rw [← map_pow, ti, sum_pow_char, map_sum, LinearMap.sum_apply, Finset.sum_apply] at hv
    simp only [← map_pow, act_of] at hv
    exact hv
  let matching := (univ : Finset (Fin q)).filter (λ k ↦ c (a * mu k ^ q) = c a)
  have hm : (matching.card : ZMod q) = 0 := by
    simpa only [matching, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator] using hsum
  have hd : q ∣ matching.card := (ZMod.natCast_eq_zero_iff _ _).mp hm
  have h0 : (⟨0, (Fact.out : Nat.Prime q).pos⟩ : Fin q) ∈ matching := by
    have h1 : mu (⟨0, (Fact.out : Nat.Prime q).pos⟩ : Fin q) = 1 := rfl
    exact mem_filter.mpr ⟨mem_univ _, by rw [h1, one_pow, mul_one]⟩
  have hle : matching.card ≤ q := by simpa using card_le_univ matching
  have he : matching = univ := by
    apply eq_univ_of_card
    simpa using le_antisymm hle (Nat.le_of_dvd (card_pos.mpr ⟨_, h0⟩) hd)
  exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ matching)).2

lemma adM (a b : ℕ+) (f : ℕ+ → ℂ) :
    act ℂ (em ℂ ℕ+ (a * b)) f =
      act ℂ (em ℂ ℕ+ a) (act ℂ (em ℂ ℕ+ b) f) := by
  rw [map_mul (em ℂ ℕ+), map_mul, co]

lemma ac (u v : MonoidAlgebra ℂ ℕ+) (f : ℕ+ → ℂ) :
    act ℂ u (act ℂ v f) = act ℂ v (act ℂ u f) := by
  calc
    _ = act ℂ (u * v) f := by rw [map_mul, co]
    _ = act ℂ (v * u) f := by rw [mul_comm]
    _ = _ := by rw [map_mul, co]

lemma fe {q : ℕ} {ζ : ℂ} (hq : 0 < q) (hz : IsPrimitiveRoot ζ q)
    (m : ℕ+) (f : ℕ+ → ℂ) (hf : f ≠ 0)
    (hperiod : act ℂ (em ℂ ℕ+ m ^ q) f = f) :
    ∃ j : Fin q, ∃ u : MonoidAlgebra ℂ ℕ+,
      act ℂ u f ≠ 0 ∧ act ℂ (em ℂ ℕ+ m) (act ℂ u f) = ζ ^ j.val • act ℂ u f := by
  classical
  let d := em ℂ ℕ+ m
  let factor (z : ℂ) := d - algebraMap ℂ (MonoidAlgebra ℂ ℕ+) z
  have hfactor : d ^ q - 1 = ∏ z ∈ nthRootsFinset q (1 : ℂ), factor z := by
    simpa [factor] using congrArg (aeval d) (X_pow_sub_one_eq_prod hq hz)
  have hann : act ℂ (∏ z ∈ nthRootsFinset q (1 : ℂ), factor z) f = 0 := by
    rw [← hfactor, map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply, hperiod, sub_self]
  have find (s : Finset ℂ) (h : act ℂ (∏ z ∈ s, factor z) f = 0) :
      ∃ z ∈ s, ∃ u : MonoidAlgebra ℂ ℕ+,
        act ℂ u f ≠ 0 ∧ act ℂ d (act ℂ u f) = z • act ℂ u f := by
    induction s using Finset.induction_on with
    | empty => simp [hf] at h
    | insert z s hzs ih =>
      let u := ∏ w ∈ s, factor w
      by_cases hu : act ℂ u f = 0
      · obtain ⟨w, hw, v, hn, hv⟩ := ih hu
        exact ⟨w, mem_insert_of_mem hw, v, hn, hv⟩
      · rw [prod_insert hzs, map_mul, co] at h
        change act ℂ (factor z) (act ℂ u f) = 0 at h
        refine ⟨z, mem_insert_self z s, u, hu, ?_⟩
        change act ℂ (d - algebraMap ℂ _ z) (act ℂ u f) = 0 at h
        rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, sub_eq_zero] at h
        simpa using h
  obtain ⟨z, hzmem, u, hu, huv⟩ := find _ hann
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hq (1 : ℂ)).mp hzmem)
  exact ⟨⟨j, hj⟩, u, hu, huv⟩

lemma je {q : ℕ} {ζ : ℂ} (hq : 0 < q) (hz : IsPrimitiveRoot ζ q)
    (f : ℕ+ → ℂ) (hf : f ≠ 0) (hzero : act ℂ (ti ℂ q) f = 0)
    (hperiod : ∀ i : Fin q, act ℂ (em ℂ ℕ+ (mu i) ^ q) f = f) :
    ∃ g : ℕ+ → ℂ, g ≠ 0 ∧ act ℂ (ti ℂ q) g = 0 ∧
      ∃ e : Fin q → Fin q, ∀ i, act ℂ (em ℂ ℕ+ (mu i)) g = ζ ^ (e i).val • g := by
  classical
  let d (i : Fin q) := em ℂ ℕ+ (mu i)
  have build (s : Finset (Fin q)) :
      ∃ g : ℕ+ → ℂ, g ≠ 0 ∧ act ℂ (ti ℂ q) g = 0 ∧
        (∀ i : Fin q, act ℂ (d i ^ q) g = g) ∧
        ∀ i ∈ s, ∃ j : Fin q, act ℂ (d i) g = ζ ^ j.val • g := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, hzero, hperiod, by simp⟩
    | insert i s hi ih =>
      obtain ⟨g, hg, hgzero, hgperiod, hprev⟩ := ih
      obtain ⟨e, u, hnew, he⟩ := fe hq hz (mu i) g hg (hgperiod i)
      refine ⟨act ℂ u g, hnew, ?_, ?_, ?_⟩
      · rw [ac, hgzero, map_zero]
      · intro j
        rw [ac, hgperiod]
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨e, he⟩
        · obtain ⟨a, ha⟩ := hprev j hj
          exact ⟨a, by rw [ac, ha, LinearMap.map_smul]⟩
  obtain ⟨g, hg, hgzero, _, hprev⟩ := build univ
  choose e he using λ i ↦ hprev i (mem_univ i)
  exact ⟨g, hg, hgzero, e, he⟩

lemma piM {q : ℕ} {ζ : ℂ} (hp : q.Prime) (hζ : IsPrimitiveRoot ζ q)
    (e : Fin q → Fin q) (hsum : ∑ i, ζ ^ (e i).val = 0) : iF e := by
  classical
  let count (j : Fin q) : ℤ := ∑ i : Fin q, if e i = j then 1 else 0
  have hor : ∑ j : Fin q, (count j : ℂ) * ζ ^ j.val = 0 := by
    simp only [count, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true, one_mul]
    exact hsum
  have heq := (hζ.sum_eq_zero_iff_forall_eq_int hp count).mp hor
  have hs : Function.Surjective e := by
    intro j
    let k : Fin q := ⟨0, hp.pos⟩
    by_contra! hn
    have hz : count j = 0 := by simp [count, hn]
    have hpos : 1 ≤ count (e k) := by
      calc
        1 = (if e k = e k then 1 else 0 : ℤ) := by simp
        _ ≤ _ := single_le_sum (f := λ i ↦ if e i = e k then (1 : ℤ) else 0)
            (λ i _ ↦ by split <;> norm_num) (mem_univ k)
    rw [heq (e k) j, hz] at hpos
    norm_num at hpos
  exact Finite.injective_iff_surjective.mpr hs

def IL (q : ℕ) (h : ℕ → ZMod q) : Prop :=
  Inj h (ic 1 q) ∧ h 1 = 0 ∧
    ∀ a b, 0 < a → 0 < b → a * b ≤ q → h (a * b) = h a + h b

lemma lc {q : ℕ} (hp : q.Prime) (c : ℕ+ → Fin q)
    (hc : ∀ a, iF λ i : Fin q => c (a * mu i)) :
    ∃ h : ℕ → ZMod q, IL q h := by
  classical
  have : Fact q.Prime := ⟨hp⟩
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hp.ne_zero
  let f (a : ℕ+) : ℂ := (if c a = c 1 then (q : ℂ) else 0) - 1
  have hqne : (q : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
  have hf : f ≠ 0 := by
    intro h
    have e := congrFun h 1
    exact hqne (sub_eq_zero.mp (by simpa [f] using e))
  have hzero : act ℂ (ti ℂ q) f = 0 := by
    funext a
    have hscaled := congrArg (λ x : ℂ => x * (q : ℂ))
      (iS (R := ℂ) c hc a (c 1))
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at hscaled
    simp [f, sum_sub_distrib, hscaled]
  have hperiod (i : Fin q) : act ℂ (em ℂ ℕ+ (mu i) ^ q) f = f := by
    funext a
    rw [← map_pow, act_of]
    simp [f, cP c hc]
  obtain ⟨g, hg, hgzero, e, he⟩ := je hp.pos hζ f hf hzero hperiod
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! hh
    exact hg (funext hh)
  have hsum : ∑ i : Fin q, ζ ^ (e i).val = 0 := by
    have hxzero := congrFun hgzero x
    unfold ti at hxzero
    simp only [map_sum, LinearMap.sum_apply, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, ← sum_mul] at hxzero
    exact (mul_eq_zero.mp hxzero).resolve_right hx
  have hinj := piM hp hζ e hsum
  let expn (n : ℕ) : ℕ := if h : 0 < n ∧ n ≤ q then (e ⟨n - 1, by omega⟩).val else 0
  let h (n : ℕ) : ZMod q := expn n
  have bounded (n : ℕ) (hn : 0 < n) (hnq : n ≤ q) : expn n < q := by
    simp only [expn, dif_pos (show 0 < n ∧ n ≤ q from ⟨hn, hnq⟩)]
    exact Fin.isLt _
  have heigen (n : ℕ) (hn : 0 < n) (hnq : n ≤ q) :
      act ℂ (em ℂ ℕ+ ⟨n, hn⟩) g = ζ ^ expn n • g := by
    have hindex : mu (⟨n-1, by omega⟩ : Fin q) = ⟨n, hn⟩ := by
      apply Subtype.ext
      change n - 1 + 1 = n
      omega
    simpa [expn, dif_pos (show 0 < n ∧ n ≤ q from ⟨hn, hnq⟩), hindex] using he (⟨n - 1, by omega⟩ : Fin q)
  have hmul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a * b ≤ q) :
      h (a * b) = h a + h b := by
    have haq : a ≤ q := (Nat.le_mul_of_pos_right a hb).trans hab
    have hbq : b ≤ q := (Nat.le_mul_of_pos_left b ha).trans hab
    let ofPNat := em ℂ ℕ+
    have huv : (⟨a * b, Nat.mul_pos ha hb⟩ : ℕ+) = (⟨a, ha⟩ : ℕ+) * (⟨b, hb⟩ : ℕ+) := rfl
    have hs : ζ ^ expn (a * b) • g = ζ ^ (expn a + expn b) • g := by
      calc
        ζ ^ expn (a * b) • g = act ℂ (ofPNat ⟨a * b, Nat.mul_pos ha hb⟩) g :=
          (heigen _ _ hab).symm
        _ = act ℂ (ofPNat ⟨a, ha⟩) (act ℂ (ofPNat ⟨b, hb⟩) g) := by
          exact (congrArg (λ m : ℕ+ => act ℂ (ofPNat m) g) huv).trans
            (adM (⟨a, ha⟩ : ℕ+) (⟨b, hb⟩ : ℕ+) g)
        _ = ζ ^ (expn a + expn b) • g := by
          rw [heigen b hb hbq, LinearMap.map_smul, heigen a ha haq, smul_smul, pow_add, mul_comm]
    have hpow : ζ ^ expn (a * b) = ζ ^ (expn a + expn b) :=
      mul_right_cancel₀ hx (congrFun hs x)
    have hm : expn (a * b) ≡ expn a + expn b [MOD q] := by
      rw [hζ.eq_orderOf]
      exact (hζ.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq.mp hpow
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hm
    simpa [h, Nat.cast_add] using hcast
  refine ⟨h, ?_, ?_, hmul⟩
  · intro a ha b hb heq
    rw [Set.mem_Icc] at ha hb
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have heq' := congrArg ZMod.val heq
    change (↑(expn a) : ZMod q).val = (↑(expn b) : ZMod q).val at heq'
    rw [ZMod.val_natCast_of_lt (bounded a ha0 ha.2), ZMod.val_natCast_of_lt (bounded b hb0 hb.2)] at heq'
    have heq'' : (e (⟨a - 1, by omega⟩ : Fin q)).val = (e (⟨b - 1, by omega⟩ : Fin q)).val := by
      simpa only [expn, dif_pos (show 0 < a ∧ a ≤ q from ⟨ha0, ha.2⟩), dif_pos (show 0 < b ∧ b ≤ q from ⟨hb0, hb.2⟩)] using heq'
    have := congrArg Fin.val (hinj (Fin.ext heq''))
    change a - 1 = b - 1 at this
    omega
  · have ha := hmul 1 1 (by decide) (by decide) (by simpa using hp.one_lt.le)
    simp only [mul_one, left_eq_add] at ha
    exact ha



structure E where
  label : ℕ
  cofactor : ℕ
  exponent : ℕ
  deriving DecidableEq

structure B where
  prime : ℕ
  linear : List E
  higher : List E
  runs : List (ℕ × ℕ)
  saved : List E
  deriving Inhabited

def B.entries (b : B) : List E := b.linear ++ b.higher

structure T where
  used : ℕ
  packed : ℕ

def G (s : T) (n : ℕ) : ℕ :=
  bn 255 (sr s.packed (Nat.mul 8 n))

def W (u n v : ℕ) : ℕ :=
  let slot := sl 255 (Nat.mul 8 n)
  bo (Nat.xor u (bn u slot)) (sl v (Nat.mul 8 n))

def ini : T := ⟨1, 0⟩

def F {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- The bit mask with bits 0 through 210 set. -/
def fu : ℕ := 3291009114642412084309938365114701009965471731267159726697218047

/-- Three consecutive copies of the unused-residue mask. -/
def pf (used : ℕ) : ℕ :=
  Nat.mul (Nat.xor fu used) 10830740992659433045228180406808920716548582325686783496759685865066873598258137174309838388958996236908406149085142429154148353

def m2 (n : ℕ) : ℕ := Nat.mod n 211

def pm (n : ℕ) : ℕ := bo (bn n fu) (sr n 211)

def w2 (u : ℕ) : ℕ := bn u (sr u 1)

def w3 (u t : ℕ) : ℕ := bn t (sr u 2)

def w5 (u t : ℕ) : ℕ := bn (bn t (sr t 2)) (sr u 4)

def rwM (u : ℕ) (len : ℕ) : ℕ :=
  let pair := w2 u
  let triple := w3 u pair
  let four := bn pair (sr pair 2)
  match len with
  | 1 => u
  | 2 => pair
  | 3 => triple
  | 4 => four
  | 5 => w5 u pair
  | 6 => bn four (sr pair 4)
  | _ => bn four (sr triple 4)

/-- The low 211 bits enumerate shifts whose translated runs avoid the used residues. -/
def fo (state : T) (runs : List (ℕ × ℕ)) : ℕ :=
  F (pf state.used) λ free ↦ loop state free runs fu
where
  loop (state : T) (free : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
    | [], allowed => allowed
    | (cofactor, len) :: rest, allowed =>
      bif sn allowed 0 then 0 else
        loop state free rest (bn allowed
          (sr (rwM free len) (G state cofactor)))

def am : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, start, bits, test => bif sn bits 0 then false else test start
  | depth + 1, start, bits, test =>
    bif sn bits 0 then false else
      let half := Nat.pow 2 depth
      bif am depth start (Nat.mod bits (Nat.pow 2 half)) test then true else
        am depth (Nat.add start half) (sr bits half) test

def bt (n i : ℕ) : Bool :=
  Bool.not (sn (bn 1 (sr n i)) 0)

/-- Cofactor labels whose residues can be read by a later batch. -/
def store (n : ℕ) : Bool :=
  Nat.testBit 18446744147983720446 n

def pl (w : ℕ) : List E → T → Option T
  | [], state => some state
  | row :: rows, state =>
    F (Nat.mod (Nat.add (G state row.cofactor) (Nat.mul row.exponent w)) 211) λ v ↦
      bif bt state.used v then none
      else pl w rows ⟨bo state.used (sl 1 v),
        bif store row.label then W state.packed row.label v else state.packed⟩

def LM (state : T) (runs : List (ℕ × ℕ)) : ℕ :=
  let both := runs.foldl (λ mask (n, len) ↦
    bo mask (sl (Nat.sub (Nat.pow 2 len) 1) (G state n))) 0
  pm both

def wl (state : T) (rows : List E) (w : ℕ) : ℕ :=
  rows.foldl (λ packed row ↦
    W packed row.label (Nat.mod (Nat.add (G state row.cofactor) w) 211)) state.packed

def SM (mask w : ℕ) : ℕ :=
  Nat.mod (sl mask w) fu

def scM (mask w : ℕ) : ℕ :=
  ((mask <<< w) ||| (mask >>> (211-w))) &&& fu

def sh : List B → T → Bool
  | [], _ => true
  | b :: rest, state =>
    F state.used λ used ↦
      F state.packed λ packed ↦
        let state := (⟨used, packed⟩ : T)
        let offsets := fo state b.runs
        bif sn offsets 0 then false else
          F (LM state b.runs) λ mask ↦
            am 8 0 offsets λ w ↦
              let next : T := ⟨bo used (SM mask w), wl state b.saved w⟩
              match pl w b.higher next with
              | none => false
              | some next => sh rest next

def batches : List B := [
  ⟨2, [⟨2, 1, 1⟩],
    [⟨4, 1, 2⟩, ⟨8, 1, 3⟩, ⟨16, 1, 4⟩, ⟨32, 1, 5⟩, ⟨64, 1, 6⟩, ⟨128, 1, 7⟩], [(1, 1)], [⟨2, 1, 1⟩]⟩,
  ⟨3, [⟨3, 1, 1⟩, ⟨6, 2, 1⟩, ⟨12, 4, 1⟩, ⟨24, 8, 1⟩, ⟨48, 16, 1⟩, ⟨96, 32, 1⟩, ⟨192, 64, 1⟩],
    [⟨9, 1, 2⟩, ⟨27, 1, 3⟩, ⟨81, 1, 4⟩, ⟨18, 2, 2⟩, ⟨54, 2, 3⟩, ⟨162, 2, 4⟩, ⟨36, 4, 2⟩, ⟨108, 4, 3⟩, ⟨72, 8, 2⟩, ⟨144, 16, 2⟩], [(1, 7)], [⟨3, 1, 1⟩, ⟨6, 2, 1⟩, ⟨12, 4, 1⟩, ⟨24, 8, 1⟩]⟩,
  ⟨5, [⟨5, 1, 1⟩, ⟨10, 2, 1⟩, ⟨15, 3, 1⟩, ⟨20, 4, 1⟩, ⟨30, 6, 1⟩, ⟨40, 8, 1⟩, ⟨45, 9, 1⟩, ⟨60, 12, 1⟩, ⟨80, 16, 1⟩, ⟨90, 18, 1⟩, ⟨120, 24, 1⟩, ⟨135, 27, 1⟩, ⟨160, 32, 1⟩, ⟨180, 36, 1⟩],
    [⟨25, 1, 2⟩, ⟨125, 1, 3⟩, ⟨50, 2, 2⟩, ⟨75, 3, 2⟩, ⟨100, 4, 2⟩, ⟨150, 6, 2⟩, ⟨200, 8, 2⟩], [(1, 6), (3, 4), (9, 3), (27, 1)], [⟨5, 1, 1⟩, ⟨10, 2, 1⟩, ⟨15, 3, 1⟩, ⟨20, 4, 1⟩, ⟨30, 6, 1⟩]⟩,
  ⟨7, [⟨7, 1, 1⟩, ⟨14, 2, 1⟩, ⟨21, 3, 1⟩, ⟨28, 4, 1⟩, ⟨35, 5, 1⟩, ⟨42, 6, 1⟩, ⟨56, 8, 1⟩, ⟨63, 9, 1⟩, ⟨70, 10, 1⟩, ⟨84, 12, 1⟩, ⟨105, 15, 1⟩, ⟨112, 16, 1⟩, ⟨126, 18, 1⟩, ⟨140, 20, 1⟩, ⟨168, 24, 1⟩, ⟨175, 25, 1⟩, ⟨189, 27, 1⟩, ⟨210, 30, 1⟩],
    [⟨49, 1, 2⟩, ⟨98, 2, 2⟩, ⟨147, 3, 2⟩, ⟨196, 4, 2⟩], [(1, 5), (3, 4), (5, 3), (9, 2), (15, 2), (25, 1), (27, 1)], [⟨7, 1, 1⟩, ⟨14, 2, 1⟩]⟩,
  ⟨11, [⟨11, 1, 1⟩, ⟨22, 2, 1⟩, ⟨33, 3, 1⟩, ⟨44, 4, 1⟩, ⟨55, 5, 1⟩, ⟨66, 6, 1⟩, ⟨77, 7, 1⟩, ⟨88, 8, 1⟩, ⟨99, 9, 1⟩, ⟨110, 10, 1⟩, ⟨132, 12, 1⟩, ⟨154, 14, 1⟩, ⟨165, 15, 1⟩, ⟨176, 16, 1⟩, ⟨198, 18, 1⟩],
    [⟨121, 1, 2⟩], [(1, 5), (3, 3), (5, 2), (7, 2), (9, 2), (15, 1)], [⟨11, 1, 1⟩]⟩,
  ⟨13, [⟨13, 1, 1⟩, ⟨26, 2, 1⟩, ⟨39, 3, 1⟩, ⟨52, 4, 1⟩, ⟨65, 5, 1⟩, ⟨78, 6, 1⟩, ⟨91, 7, 1⟩, ⟨104, 8, 1⟩, ⟨117, 9, 1⟩, ⟨130, 10, 1⟩, ⟨143, 11, 1⟩, ⟨156, 12, 1⟩, ⟨182, 14, 1⟩, ⟨195, 15, 1⟩, ⟨208, 16, 1⟩],
    [⟨169, 1, 2⟩], [(1, 5), (3, 3), (5, 2), (7, 2), (9, 1), (11, 1), (15, 1)], []⟩,
  ⟨17, [⟨17, 1, 1⟩, ⟨34, 2, 1⟩, ⟨51, 3, 1⟩, ⟨68, 4, 1⟩, ⟨85, 5, 1⟩, ⟨102, 6, 1⟩, ⟨119, 7, 1⟩, ⟨136, 8, 1⟩, ⟨153, 9, 1⟩, ⟨170, 10, 1⟩, ⟨187, 11, 1⟩, ⟨204, 12, 1⟩],
    [], [(1, 4), (3, 3), (5, 2), (7, 1), (9, 1), (11, 1)], []⟩,
  ⟨19, [⟨19, 1, 1⟩, ⟨38, 2, 1⟩, ⟨57, 3, 1⟩, ⟨76, 4, 1⟩, ⟨95, 5, 1⟩, ⟨114, 6, 1⟩, ⟨133, 7, 1⟩, ⟨152, 8, 1⟩, ⟨171, 9, 1⟩, ⟨190, 10, 1⟩, ⟨209, 11, 1⟩],
    [], [(1, 4), (3, 2), (5, 2), (7, 1), (9, 1), (11, 1)], []⟩,
  ⟨23, [⟨23, 1, 1⟩, ⟨46, 2, 1⟩, ⟨69, 3, 1⟩, ⟨92, 4, 1⟩, ⟨115, 5, 1⟩, ⟨138, 6, 1⟩, ⟨161, 7, 1⟩, ⟨184, 8, 1⟩, ⟨207, 9, 1⟩],
    [], [(1, 4), (3, 2), (5, 1), (7, 1), (9, 1)], []⟩,
  ⟨29, [⟨29, 1, 1⟩, ⟨58, 2, 1⟩, ⟨87, 3, 1⟩, ⟨116, 4, 1⟩, ⟨145, 5, 1⟩, ⟨174, 6, 1⟩, ⟨203, 7, 1⟩],
    [], [(1, 3), (3, 2), (5, 1), (7, 1)], []⟩,
  ⟨31, [⟨31, 1, 1⟩, ⟨62, 2, 1⟩, ⟨93, 3, 1⟩, ⟨124, 4, 1⟩, ⟨155, 5, 1⟩, ⟨186, 6, 1⟩],
    [], [(1, 3), (3, 2), (5, 1)], []⟩,
  ⟨37, [⟨37, 1, 1⟩, ⟨74, 2, 1⟩, ⟨111, 3, 1⟩, ⟨148, 4, 1⟩, ⟨185, 5, 1⟩],
    [], [(1, 3), (3, 1), (5, 1)], []⟩,
  ⟨41, [⟨41, 1, 1⟩, ⟨82, 2, 1⟩, ⟨123, 3, 1⟩, ⟨164, 4, 1⟩, ⟨205, 5, 1⟩],
    [], [(1, 3), (3, 1), (5, 1)], []⟩]

def fs : Option T := pl 1 batches.head!.entries ini

def caS (free x1 x3 x5 x7 x15 : ℕ) : ℕ :=
  bn (bn fu (sr (rwM free 5) x1))
    (bn (sr (rwM free 3) x3)
      (bn (sr (rwM free 2) x5)
        (bn (sr (rwM free 2) x7) (sr (rwM free 1) x15))))

def ca (free pair x3 x5 x7 x15 : ℕ) : ℕ :=
  bn (bn fu (w5 free pair))
    (bn (sr (w3 free pair) x3)
      (bn (sr pair x5)
        (bn (sr pair x7) (sr free x15))))

def p11 : B := (batches.drop 4).head!
def p13 : B := (batches.drop 5).head!

def m11 (s : T) : ℕ :=
  pm (bo (bo (bo (bo (bo (bo (0) (sl 31 (G s 1))) (sl 7 (G s 3))) (sl 3 (G s 5))) (sl 3 (G s 7))) (sl 3 (G s 9))) (sl 1 (G s 15)))

def m13 (s : T) : ℕ :=
  pm (bo (bo (bo (bo (bo (bo (bo (0) (sl 31 (G s 1))) (sl 7 (G s 3))) (sl 3 (G s 5))) (sl 3 (G s 7))) (sl 1 (G s 9))) (sl 1 (G s 11))) (sl 1 (G s 15)))

lemma eq11 (s : T) : m11 s = LM s p11.runs := rfl

lemma eq13 (s : T) : m13 s = LM s p13.runs := rfl

def cq (used mask w : ℕ) (next : ℕ → Bool) : Bool :=
  F (m2 (Nat.add w w)) λ square ↦
    bif bt used square || bt mask w then false
    else next (bo (bo used (SM mask w)) (sl 1 square))

def s11 (s : T) (x3 x5 x7 x9 x15 w11 : ℕ) : Bool :=
  F s.used λ used ↦
  F (pf used) λ free ↦
  F (w2 free) λ pair ↦
    let cand := bn (ca free pair x3 x5 x7 x15)
      (bn (sr free x9) (sr free w11))
    am 8 0 cand λ w ↦
      cq used (m13 s) w λ newUsed ↦
        sh (batches.drop 6) ⟨newUsed, s.packed⟩

/-- The batches for 11 and 13 share five runs, with their squares checked separately. -/
def s7S (s : T) : Bool :=
  F s.used λ used ↦ F s.packed λ packed ↦
    let s : T := ⟨used, packed⟩
    F (G s 3) λ x3 ↦
    F (G s 5) λ x5 ↦ F (G s 7) λ x7 ↦
    F (G s 9) λ x9 ↦ F (G s 15) λ x15 ↦
    F (m11 s) λ mask ↦
    F (pf used) λ free ↦
    F (w2 free) λ pair ↦
      let cand := bn (ca free pair x3 x5 x7 x15) (sr pair x9)
      am 8 0 cand λ w ↦
        cq used mask w λ newUsed ↦
          s11 ⟨newUsed, W packed 11 w⟩ x3 x5 x7 x9 x15 w

/-- The batches for 11 and 13 share five runs, with their squares checked separately. -/
def searchAfterSeven (s : T) : Bool :=
  F s.used λ used ↦ F s.packed λ packed ↦
    let s : T := ⟨used, packed⟩
    F (G s 3) λ x3 ↦ F (G s 5) λ x5 ↦
    F (G s 7) λ x7 ↦ F (G s 9) λ x9 ↦
    F (G s 15) λ x15 ↦
    F (m11 s) λ occupied11 ↦
    F (pf used) λ free ↦
    F (w2 free) λ pair ↦
      let cand := bn (ca free pair x3 x5 x7 x15) (sr pair x9)
      am 8 0 cand λ w11 ↦
        F (m2 (Nat.add w11 w11)) λ q11 ↦
          bif bt used q11 || bt occupied11 w11 then false else
            F (bo (bo used (SM occupied11 w11)) (sl 1 q11)) λ used11 ↦
            F (pf used11) λ free11 ↦
            F (w2 free11) λ pair11 ↦
              let cand13 := bn (ca free11 pair11 x3 x5 x7 x15)
                (bn (sr free11 x9) (sr free11 w11))
              am 8 0 cand13 λ w13 ↦
                F (m2 (Nat.add w13 w13)) λ q13 ↦
                  let occupied13 := m13 ⟨used11, W packed 11 w11⟩
                  bif bt used11 q13 || bt occupied13 w13 then false else
                    let used13 := bo (bo used11 (SM occupied13 w13)) (sl 1 q13)
                    sh (batches.drop 6) ⟨used13, W packed 11 w11⟩

lemma es7 (s : T) :
    searchAfterSeven s = s7S s := rfl

def sw (b : B) (s : T) (next : T → Bool) : Bool :=
  F s.used λ used ↦ F s.packed λ packed ↦
  let s : T := ⟨used, packed⟩
  F (LM s b.runs) λ mask ↦
    am 8 0 (fo s b.runs) λ w ↦
      let advanced : T := ⟨bo used (SM mask w), wl s b.saved w⟩
      match pl w b.higher advanced with
      | none => false
      | some out => next out

def p7 : B := (batches.drop 3).head!

/-- The four exponent-two entries in the batch for 7 can be placed as translates of one mask. -/
def hi7 : B :=
  ⟨49, [⟨49, 1, 1⟩, ⟨98, 2, 1⟩, ⟨147, 3, 1⟩, ⟨196, 4, 1⟩], [], [(1, 3), (3, 1)], []⟩

def searchAfterFive (s : T) : Bool :=
  F s.used λ used ↦ F s.packed λ packed ↦
  let s : T := ⟨used, packed⟩
  F (LM s p7.runs) λ mask ↦
  F (LM s hi7.runs) λ baseHigh ↦
    am 8 0 (fo s p7.runs) λ w ↦
      let linear : T := ⟨bo used (SM mask w), wl s p7.saved w⟩
      F (SM baseHigh (m2 (Nat.add w w))) λ highMask ↦
        bif sn (bn linear.used highMask) 0 then
          searchAfterSeven ⟨bo linear.used highMask, linear.packed⟩
        else false

def searchFor3 (w : ℕ) : Bool :=
  match fs.bind (pl w batches.tail.head!.entries) with
  | none => false
  | some s => sw (batches.drop 2).head! s searchAfterFive

lemma eB (n i : ℕ) : bt n i = n.testBit i := by
  let x := bn 1 (sr n i)
  change (!sn x 0) = (x != 0)
  cases he : sn x 0 with
  | false =>
    have hne : x ≠ 0 := by intro h; rw [h, Nat.beq_refl] at he; contradiction
    simp [hne]
  | true => simp [eb he]

lemma eF : fu = 2 ^ 211 - 1 := rfl

lemma fE {α : Type} (n : ℕ) (f : ℕ → α) : F n f = f n := by
  cases n <;> rfl

lemma rb (st : T) (n j : ℕ) (hj : j < 8) :
    (G st n).testBit j = st.packed.testBit (8*n+j) := by
  change (255 &&& (st.packed >>> (8*n))).testBit j = _
  rw [Nat.and_comm, show (255 : ℕ) = 2^8 - 1 by rfl, lm]
  simp only [Nat.testBit_mod_two_pow, bR, decide_eq_true hj, Bool.true_and]

lemma sb (i n j : ℕ) (hj : j < 8) :
    (255 <<< (8 * n) : ℕ).testBit (8 * i + j) = decide (i = n) := by
  rw [bL]
  by_cases he : i = n
  · subst i
    have hs : 8*n ≤ 8*n + j := by omega
    have he' : 8*n+j-8*n = j := by omega
    change (decide _ && (2 ^ 8 - 1 : ℕ).testBit _) = _
    simp only [he', hs, decide_true, lb, hj, Bool.true_and]
  · by_cases hi : i < n
    · have hs : ¬8*n ≤ 8*i+j := by omega
      simp [he, hs]
    · have hge : 8 ≤ 8*i+j-8*n := by omega
      change (_ && (2 ^ 8 - 1 : ℕ).testBit _) = _
      simp only [lb, not_lt_of_ge hge, decide_false, Bool.and_false, he]

lemma gw (st : T) (i n v u : ℕ) (hv : v < 256) :
    G ⟨u, W st.packed n v⟩ i = if i = n then v else G st i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · rw [rb _ _ _ hj]
    change ((st.packed ^^^ (st.packed &&& (255 <<< (8*n)))) ||| (v <<< (8*n))).testBit
      (8*i+j) = _
    simp only [br, Nat.testBit_xor, ba, sb _ _ _ hj, bL]
    by_cases he : i = n
    · subst i
      have hk : 8*n+j-8*n = j := by omega
      simp [hk]
    · rw [if_neg he, rb _ _ _ hj]
      by_cases hi : i < n
      · have hs : ¬8*n ≤ 8*i+j := by omega
        simp [he, hs]
      · have hs : 8 ≤ 8*i+j-8*n := by omega
        have hz : v.testBit (8*i+j-8*n) = false :=
          bl (hv.trans_le (pR (by decide : 0 < 2) hs))
        simp [he, hz]
  · have hwhole (x : T) : (G x i).testBit j = false := by
      apply bl
      have hsmall : G x i < 2^8 := by
        change 255 &&& (x.packed >>> (8*i)) < 2^8
        rw [Nat.and_comm]
        exact Nat.and_lt_two_pow _ (by decide)
      exact hsmall.trans_le (pR (by decide : 0 < 2) (le_of_not_gt hj))
    rw [hwhole]
    split
    · exact (bl (hv.trans_le
        (pR (by decide : 0 < 2) (le_of_not_gt hj)))).symm
    · exact (hwhole st).symm

def XL (ks : List ℕ) (rows : List E) : List ℕ :=
  rows.foldl (λ labels row ↦ row.label :: labels) ks

def ER (p : ℕ) : List E → List ℕ → Prop
  | [], _ => True
  | row :: rows, ks =>
    row.label ∉ ks ∧ row.cofactor ∈ ks ∧ store row.cofactor = true ∧
    0 < row.label ∧ row.label ≤ 211 ∧ p ^ row.exponent * row.cofactor = row.label ∧
    ER p rows (row.label :: ks)

private instance decidableEntriesReady (p : ℕ) (rows : List E) (ks : List ℕ) :
    Decidable (ER p rows ks) := by
  induction rows generalizing ks with
  | nil => simp only [ER]; infer_instance
  | cons row rows ih =>
    simp only [ER]
    have := ih (row.label :: ks)
    infer_instance

def BR (b : B) (ks : List ℕ) : Prop :=
  0 < b.prime ∧ b.prime ≤ 211 ∧ ER b.prime b.entries ks ∧
    ∀ row ∈ b.linear, row.exponent = 1 ∧ row.cofactor ∈ ks ∧ store row.cofactor = true ∧ row.label ∉ ks ∧
      0 < row.label ∧ row.label ≤ 211 ∧ b.prime * row.cofactor = row.label

private instance decidableBatchReady (b : B) (ks : List ℕ) : Decidable (BR b ks) := by
  unfold BR
  infer_instance

def BsR : List B → List ℕ → Prop
  | [], _ => True
  | b :: rest, ks => BR b ks ∧ BsR rest (XL ks b.entries)

private instance decidableBatchesReady (bs : List B) (ks : List ℕ) :
    Decidable (BsR bs ks) := by
  induction bs generalizing ks with
  | nil => simp only [BsR]; infer_instance
  | cons b rest ih =>
    simp only [BsR]
    have := ih (XL ks b.entries)
    infer_instance

def TR (h : ℕ → ZMod 211) (ks : List ℕ) (s : T) : Prop :=
  (∀ n ∈ ks, 0 < n ∧ n ≤ 211 ∧ (store n = true → G s n = (h n).val)) ∧
    ∀ v, s.used.testBit v = true → ∃ n ∈ ks, (h n).val = v

lemma noC (h : ℕ → ZMod 211) (hinj : Inj h (ic 1 211))
    {s : T} {ks : List ℕ} (hst : TR h ks s)
    {n : ℕ} (hn : 0 < n) (hnq : n ≤ 211) (hnfresh : n ∉ ks) :
    s.used.testBit (h n).val = false := by
  cases he : s.used.testBit (h n).val with
  | false => rfl
  | true =>
    obtain ⟨m, hm, hmval⟩ := hst.2 _ he
    obtain ⟨hmpos, hmq, _⟩ := hst.1 m hm
    have eq := hinj ⟨by omega, hmq⟩ ⟨by omega, hnq⟩ (ZMod.val_injective 211 hmval)
    exact (hnfresh (eq ▸ hm)).elim

lemma lp {h : ℕ → ZMod 211}
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    {p c e : ℕ} (hp : 0 < p) (hc : 0 < c) (hpc : p ^ e * c ≤ 211) :
    h (p ^ e * c) = (e : ZMod 211) * h p + h c := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : 0 < p ^ e * c := Nat.mul_pos (pow_pos hp e) hc
    rw [pow_succ' p e, mul_assoc] at hpc ⊢
    rw [hmul p _ hp hpos hpc, ih ((Nat.le_mul_of_pos_left _ hp).trans hpc), Nat.cast_succ]
    ring

lemma ev {h : ℕ → ZMod 211}
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    {s : T} {ks : List ℕ} (hst : TR h ks s) (row : E)
    {p : ℕ} (hp : 0 < p) (hc : row.cofactor ∈ ks) (hcsmall : store row.cofactor = true)
    (he : p ^ row.exponent * row.cofactor = row.label) (hr : row.label ≤ 211) :
    (G s row.cofactor + row.exponent * (h p).val) % 211 = (h row.label).val := by
  obtain ⟨hcpos, _, hcval⟩ := hst.1 _ hc
  rw [hcval hcsmall, ← ZMod.val_natCast, ← he, lp hmul hp hcpos (he ▸ hr)]
  push_cast
  simp [add_comm]

lemma iR {h : ℕ → ZMod 211} (h1 : h 1 = 0) : TR h [1] ini := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have eq : n = 1 := by simpa using hn
    subst n
    simp [ini, G, h1]
  · intro v hv
    have eq : v = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hv
    exact ⟨1, by simp, by simp [h1, eq]⟩

lemma plC {h : ℕ → ZMod 211} (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    {p : ℕ} (hp : 0 < p) (rows : List E) (ks : List ℕ) (s : T)
    (hready : ER p rows ks) (hst : TR h ks s) :
    ∃ out, pl (h p).val rows s = some out ∧ TR h (XL ks rows) out := by
  induction rows generalizing ks s with
  | nil => exact ⟨s, rfl, hst⟩
  | cons row rows ih =>
    obtain ⟨hfresh, hcofactor, hcsmall, hn, hnq, heq, htail⟩ := hready
    have hv := ev hmul hst row hp hcofactor hcsmall heq hnq
    let next : T := ⟨s.used ||| (2 ^ (h row.label).val), bif store row.label then W s.packed row.label (h row.label).val else s.packed⟩
    have hnext : TR h (row.label :: ks) next := by
      refine ⟨?_, ?_⟩
      · intro n hnmem
        rcases List.mem_cons.mp hnmem with rfl | hmem
        · refine ⟨hn, hnq, λ hs ↦ ?_⟩
          simp only [next, hs, iT, gw s row.label row.label _ _
            ((vl (h row.label)).trans (by decide : 211 < 256)), if_true]
        · obtain ⟨hpos, hbound, hval⟩ := hst.1 n hmem
          refine ⟨hpos, hbound, λ hs ↦ ?_⟩
          have hne : n ≠ row.label := λ h ↦ hfresh (h ▸ hmem)
          cases hr : store row.label
          · simpa only [next, hr, iN, G] using hval hs
          · simpa only [next, hr, iT, gw s n row.label _ _
              ((vl (h row.label)).trans (by decide : 211 < 256)), if_neg hne]
              using hval hs
      · intro v hbit
        change (s.used ||| 2 ^ (h row.label).val).testBit v = true at hbit
        simp only [br, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbit
        rcases hbit with hold | hnew
        · obtain ⟨n, hnknown, hval⟩ := hst.2 _ hold
          exact ⟨n, mt _ hnknown, hval⟩
        · exact ⟨row.label, mh .., hnew⟩
    obtain ⟨out, hout, htrack⟩ := ih (row.label :: ks) next htail hnext
    refine ⟨out, ?_, htrack⟩
    have hv' : Nat.mod (Nat.add (G s row.cofactor)
        (Nat.mul row.exponent (h p).val)) 211 = (h row.label).val := hv
    have shiftOne (v : ℕ) : sl 1 v = 2 ^ v := by
      simp only [se, Nat.shiftLeft_eq, one_mul]
    simpa only [pl, hv', fE, eB, noC h hinj hst hn hnq hfresh,
      iN, Nat.lor_eq, shiftOne, next] using hout

lemma amC {depth start bits w : ℕ} {check : ℕ → Bool}
    (hw : w < 2 ^ depth) (hbit : bits.testBit w = true) (hgood : check (start + w) = true) :
    am depth start bits check = true := by
  have nonzero {m i : ℕ} (hb : m.testBit i = true) : sn m 0 = false := by
    cases he : sn m 0 with
    | false => rfl
    | true => simp [eb he] at hb
  induction depth generalizing start bits w with
  | zero =>
    have hzero : w = 0 := by simpa using hw
    simpa only [am, nonzero hbit, iN, hzero, add_zero] using hgood
  | succ depth ih =>
    change (bif sn bits 0 then false else
      am depth start (bits % 2 ^ (2 ^ depth)) check ||
        am depth (start + 2 ^ depth) (bits >>> 2 ^ depth) check) = true
    simp only [nonzero hbit, iN, Bool.or_eq_true_iff]
    by_cases h : w < 2 ^ depth
    · left
      exact ih (start := start) (bits := bits % 2 ^ (2 ^ depth)) h
        (by simpa only [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and] using hbit) hgood
    · right
      have he : 2 ^ depth + (w - 2 ^ depth) = w := Nat.add_sub_of_le (le_of_not_gt h)
      have hlt : w - 2 ^ depth < 2 ^ depth := by rw [pow_succ] at hw; omega
      exact ih (start := start + 2 ^ depth) (bits := bits >>> 2 ^ depth) hlt
        (by simpa only [bR, he] using hbit)
        (by simpa only [Nat.add_assoc, he] using hgood)

lemma mX {n : ℕ} (ks : List ℕ) (rows : List E) :
    n ∈ XL ks rows ↔ n ∈ ks ∨ ∃ row ∈ rows, row.label = n := by
  induction rows generalizing ks with
  | nil => simp [XL]
  | cons row rows ih =>
    change n ∈ XL (row.label :: ks) rows ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h) | ⟨r, hr, e⟩)
      · exact Or.inr ⟨row, Or.inl rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, Or.inr hr, e⟩
    · rintro (h | ⟨r, (rfl | hr), he⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl he.symm)
      · exact Or.inr ⟨r, hr, he⟩

lemma xA (ks : List ℕ) (a b : List E) :
    XL ks (a ++ b) = XL (XL ks a) b := by
  simp [XL, List.foldl_append]

lemma eA {p : ℕ} (a b : List E) (ks : List ℕ)
    (h : ER p (a ++ b) ks) : ER p b (XL ks a) := by
  induction a generalizing ks with
  | nil => exact h
  | cons row rest ih => exact ih (row.label :: ks) h.2.2.2.2.2.2


def RR (b : B) : Prop :=
  (∀ r ∈ b.runs, 0 < r.2 ∧ r.2 ≤ 7 ∧ ∀ i : Fin r.2,
    ∃ row ∈ b.linear, row.cofactor = 2 ^ i.val * r.1) ∧
  b.saved = b.linear.filter (λ row ↦ store row.label)

private instance (b : B) : Decidable (RR b) := by
  unfold RR
  infer_instance

lemma ul {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) : s.used < 2 ^ 211 := by
  apply Nat.lt_pow_two_of_testBit
  intro v hv
  cases hb : s.used.testBit v with
  | false => rfl
  | true =>
    obtain ⟨n, _, hn⟩ := hst.2 v hb
    have := vl (h n)
    omega

lemma pb {used : ℕ} (hu : used < 2^211) {j : ℕ} (hj : j < 633) :
    (pf used).testBit j = !used.testBit (j % 211) := by
  let f := fu ^^^ used
  have hf : f < 2^211 := Nat.xor_lt_two_pow (by rw [eF]; omega) hu
  have hfbit (k : ℕ) (hk : k < 211) : f.testBit k = !used.testBit k := by
    simp only [f, eF, Nat.testBit_xor, lb, decide_eq_true hk]
    cases used.testBit k <;> rfl
  have he : pf used = 2^211 * (2^211 * f + f) + f := by
    change f * (2^211 * (2^211 + 1) + 1) = _
    ring
  rw [he, Nat.testBit_two_pow_mul_add _ hf]
  by_cases h1 : j < 211
  · rw [if_pos h1, ml h1, hfbit j h1]
  · rw [if_neg h1, Nat.testBit_two_pow_mul_add _ hf]
    by_cases h2 : j - 211 < 211
    · rw [if_pos h2, hfbit _ h2, show j % 211 = j - 211 by omega]
    · have h3 : j - 211 - 211 < 211 := by omega
      rw [if_neg h2, hfbit _ h3, show j % 211 = j - 211 - 211 by omega]

lemma wb {u len p : ℕ} (hlen : 0 < len) (hl : len ≤ 7)
    (h : ∀ i < len, u.testBit (p+i) = true) : (rwM u len).testBit p = true := by
  have h0 (i : ℕ) (hi : i < len) : u.testBit (i+p) = true := by
    rw [Nat.add_comm]
    exact h i hi
  have firstBit : u.testBit p = true := by simpa only [Nat.add_zero] using h 0 hlen
  interval_cases len <;>
    simp only [rwM, w2, w3, w5, Nat.land_eq, Nat.shiftRight_eq',
      ba, bR, ← Nat.add_assoc, aT]
  all_goals
    repeat' apply And.intro
    all_goals first | exact firstBit | apply h0; omega

lemma rcF {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b)
    {r : ℕ × ℕ} (hm : r ∈ b.runs) (i : Fin r.2) :
    ∃ row ∈ b.linear, (G s r.1 + i.val) % 211 = G s row.cofactor ∧
      G s r.1 < 211 := by
  obtain ⟨hlen, _, hrow⟩ := hr.1 r hm
  obtain ⟨row, hmrow, hcf⟩ := hrow i
  obtain ⟨base, hbase, hcb⟩ := hrow ⟨0, hlen⟩
  have hcb' : base.cofactor = r.1 := by simpa using hcb
  obtain ⟨_, hmem, hsmall, _, _, _, _⟩ := hb.2.2.2 row hmrow
  obtain ⟨_, hmem0, hsmall0, _, _, _, _⟩ := hb.2.2.2 base hbase
  rw [hcb'] at hmem0 hsmall0
  obtain ⟨hpos, _, hstored⟩ := hst.1 _ hmem0
  obtain ⟨_, hrowbound, hrowstored⟩ := hst.1 _ hmem
  refine ⟨row, hmrow, ?_, ?_⟩
  · rw [hstored hsmall0, hrowstored hsmall, ← ZMod.val_natCast, hcf,
      lp hmul (by decide : 0 < 2) hpos (hcf ▸ hrowbound), h2]
    push_cast
    simp [add_comm]
  · rw [hstored hsmall0]
    exact vl _

lemma rfF {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b)
    {r : ℕ × ℕ} (hm : r ∈ b.runs) :
    ((rwM (pf s.used) r.2) >>> G s r.1).testBit (h b.prime).val = true := by
  rw [bR]
  obtain ⟨hlen, hle, _⟩ := hr.1 r hm
  apply wb hlen hle
  intro i hi
  obtain ⟨row, hrow, hcf, hbase⟩ := rcF hst h2 hmul hb hr hm ⟨i, hi⟩
  have hw : (h b.prime).val < 211 := vl _
  rw [pb (ul hst) (by omega)]
  obtain ⟨hexp, hmem, hsmall, hfresh, hpos, hbound, he⟩ := hb.2.2.2 row hrow
  have e : b.prime ^ row.exponent * row.cofactor = row.label := by rwa [hexp, pow_one]
  have hv := ev hmul hst row hb.1 hmem hsmall e hbound
  simp only [hexp, one_mul] at hv
  have hv' : ((G s r.1 + (h b.prime).val) + i) % 211 = (h row.label).val := by
    calc
      _ = (((G s r.1 + i) % 211) + (h b.prime).val) % 211 := by
        rw [Nat.mod_add_mod]; congr 1; omega
      _ = (h row.label).val := by rw [hcf, hv]
  rw [hv', noC h hinj hst hpos hbound hfresh]
  rfl

lemma foC {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b) :
    (fo s b.runs).testBit (h b.prime).val = true := by
  let w := (h b.prime).val
  let free := pf s.used
  have fullBit : fu.testBit w = true := by
    rw [eF, lb, decide_eq_true (vl (h b.prime))]
  have loop (rs : List (ℕ × ℕ)) (a : ℕ) (hrs : ∀ r ∈ rs, r ∈ b.runs)
      (ha : a.testBit w = true) : (fo.loop s free rs a).testBit w = true := by
    induction rs generalizing a with
    | nil => exact ha
    | cons r rs ih =>
      obtain ⟨n, len⟩ := r
      have nz : sn a 0 = false := by
        cases he : sn a 0 with
        | false => rfl
        | true => simp [eb he] at ha
      rw [fo.loop, nz, iN]
      apply ih _ (λ r hh ↦ hrs r (mt _ hh))
      rw [Nat.land_eq, ba, ha]
      exact rfF hst h2 hinj hmul hb hr (hrs _ (mh ..))
  rw [fo, fE]
  exact loop _ _ (λ _ e ↦ e) fullBit

lemma lmO {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b)
    {v : ℕ} (hv : (LM s b.runs).testBit v = true) :
    ∃ row ∈ b.linear, G s row.cofactor = v := by
  let step (a : ℕ) (r : ℕ × ℕ) := a ||| ((2 ^ r.2 - 1) <<< G s r.1)
  have find {j : ℕ} (rs : List (ℕ × ℕ)) (a : ℕ)
      (he : (rs.foldl step a).testBit j = true) :
      a.testBit j = true ∨ ∃ r ∈ rs, ∃ i : Fin r.2, j = G s r.1 + i.val := by
    induction rs generalizing a with
    | nil => exact Or.inl he
    | cons r rs ih =>
      change (rs.foldl step (step a r)).testBit j = true at he
      rcases ih _ he with hh | ⟨r', hmem, i, ei⟩
      · simp only [step, br, bL, lb,
          Bool.or_eq_true, aT, decide_eq_true_eq] at hh
        rcases hh with ho | ⟨hle, hlt⟩
        · exact Or.inl ho
        · exact Or.inr ⟨r, mh .., ⟨j - G s r.1, hlt⟩, by change j = _ + (j - _); omega⟩
      · exact Or.inr ⟨r', mt _ hmem, i, ei⟩
  change (pm (b.runs.foldl step 0)).testBit v = true at hv
  simp only [pm, Nat.lor_eq, Nat.land_eq, Nat.shiftRight_eq', br,
    ba, bR, eF, lb,
    Bool.or_eq_true, aT, decide_eq_true_eq] at hv
  rcases hv with ⟨hbit, hlt⟩ | hbit
  · obtain ⟨r, hm, i, ei⟩ := (find _ _ hbit).resolve_left (by simp)
    obtain ⟨row, hrow, hv', _⟩ := rcF hst h2 hmul hb hr hm i
    exact ⟨row, hrow, by rw [← hv', ← ei, ml hlt]⟩
  · obtain ⟨r, hm, i, ei⟩ := (find _ _ hbit).resolve_left (by simp)
    obtain ⟨row, hrow, hv', hx⟩ := rcF hst h2 hmul hb hr hm i
    have hi : i.val < 7 := i.isLt.trans_le ((hr.1 r hm).2.1)
    exact ⟨row, hrow, by rw [← hv']; omega⟩

lemma smC {mask w : ℕ} (hm : mask < 2^211) (hw : w < 211) :
    SM mask w = scM mask w ∨ SM mask w = 0 := by
  let lo := (mask <<< w) % 2 ^ 211
  let hi := mask >>> (211-w)
  have hprod : (2 : ℕ)^211 = 2^(211-w) * 2^w := by
    rw [← pow_add]
    congr 1
    omega
  have hhi : (mask <<< w) / 2^211 = hi := by
    rw [Nat.shiftLeft_eq, hprod, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos w)]
    exact (Nat.shiftRight_eq_div_pow mask _).symm
  have hlo : lo = (mask % 2^(211-w)) <<< w := by
    dsimp only [lo]
    simp only [Nat.shiftLeft_eq]
    rw [hprod, Nat.mul_mod_mul_right]
  have hhiLt : hi < 2^w := by
    dsimp only [hi]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hprod]
    exact hm
  have hhiBound : hi < 2^211 := hhiLt.trans_le (pR (by decide) hw.le)
  have hloBound : lo < 2^211 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hor : lo + hi = lo ||| hi := by
    rw [hlo]
    exact Nat.shiftLeft_add_eq_or_of_lt hhiLt _
  have hsum : lo + hi < 2^211 := by
    rw [hor]
    exact Nat.or_lt_two_pow hloBound hhiBound
  have hclassic : scM mask w = lo ||| hi := by
    unfold scM
    rw [eF, lm, Nat.or_mod_two_pow, ml hhiBound]
  have hbits : mask <<< w = 2^211 * hi + lo := by
    have h := Nat.div_add_mod (mask <<< w) (2^211)
    rw [hhi] at h
    exact h.symm
  have hbase : (2 : ℕ)^211 = fu + 1 := by rw [eF]; omega
  have hfast : SM mask w = (lo+hi) % fu := by
    change (mask <<< w) % fu = _
    rw [hbits, hbase, add_mul, one_mul, Nat.add_assoc, Nat.mul_add_mod, Nat.add_comm hi lo]
  by_cases he : lo+hi = fu
  · right
    rw [hfast, he, Nat.mod_self]
  · left
    have hs : lo+hi < fu := by rw [hbase] at hsum; omega
    rw [hfast, ml hs, hclassic, hor]

lemma smO {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b)
    {w v : ℕ} (hw : w < 211) (hv : (SM (LM s b.runs) w).testBit v = true) :
    ∃ row ∈ b.linear, (G s row.cofactor + w) % 211 = v := by
  have hm : LM s b.runs < 2^211 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases he : (LM s b.runs).testBit k with
    | false => rfl
    | true =>
      obtain ⟨row, hrow, hvalue⟩ := lmO hst h2 hmul hb hr he
      obtain ⟨_, hmem, hsmall, _, _, _, _⟩ := hb.2.2.2 row hrow
      have hlt : G s row.cofactor < 211 := by
        rw [(hst.1 _ hmem).2.2 hsmall]
        exact vl _
      omega
  rcases smC hm hw with hrot | hzero
  · rw [hrot] at hv
    simp only [scM, ba, br, bL,
      bR, eF, lb, aT,
      Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hle, hbit⟩ | hbit, hvlt⟩
    · obtain ⟨row, hrow, e⟩ := lmO hst h2 hmul hb hr hbit
      exact ⟨row, hrow, by rw [e]; omega⟩
    · obtain ⟨row, hrow, e⟩ := lmO hst h2 hmul hb hr hbit
      obtain ⟨_, hmem, hsmall, _, _, _, _⟩ := hb.2.2.2 row hrow
      have hlt : G s row.cofactor < 211 := by
        rw [(hst.1 _ hmem).2.2 hsmall]
        exact vl _
      exact ⟨row, hrow, by omega⟩
  · simp [hzero] at hv

def al (s : T) (b : B) (w : ℕ) : T :=
  ⟨s.used ||| SM (LM s b.runs) w, wl s b.saved w⟩

lemma alC {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    {b : B} (hb : BR b ks) (hruns : RR b) :
    TR h (XL ks b.linear) (al s b (h b.prime).val) := by
  let w := (h b.prime).val
  have hw : w < 211 := vl _
  let value (r : E) := (G s r.cofactor + w) % 211
  have good (r : E) (hr : r ∈ b.linear) :
      0 < r.label ∧ r.label ≤ 211 ∧ G s r.cofactor < 211 ∧ value r = (h r.label).val := by
    obtain ⟨hexp, hmem, hcsmall, _, hpos, hbound, he⟩ := hb.2.2.2 r hr
    have he' : b.prime ^ r.exponent * r.cofactor = r.label := by rwa [hexp, pow_one]
    have hv := ev hmul hst r hb.1 hmem hcsmall he' hbound
    refine ⟨hpos, hbound, ?_, ?_⟩
    · rw [(hst.1 r.cofactor hmem).2.2 hcsmall]
      exact vl _
    · simpa [value, w, hexp] using hv
  refine ⟨?_, ?_⟩
  · intro n hmem
    have hknown := (mX ks b.linear).mp hmem
    have hn : 0 < n ∧ n ≤ 211 := by
      rcases hknown with ha | ⟨r, hr, hrn⟩
      · exact ⟨(hst.1 _ ha).1, (hst.1 _ ha).2.1⟩
      · rw [← hrn]
        exact ⟨(good r hr).1, (good r hr).2.1⟩
    refine ⟨hn.1, hn.2, λ hnsmall ↦ ?_⟩
    let write (packed : ℕ) (row : E) := W packed row.label (value row)
    let filtered := b.linear.filter (λ row ↦ store row.label)
    have fold (rs : List E) (packed : ℕ) (hsub : ∀ row ∈ rs, row ∈ filtered)
        (hex : G ⟨0, packed⟩ n = (h n).val ∨ ∃ row ∈ rs, row.label = n) :
        G ⟨0, rs.foldl write packed⟩ n = (h n).val := by
      induction rs generalizing packed with
      | nil => simpa using hex
      | cons row rows ih =>
        apply ih (write packed row) (λ r hr ↦ hsub r (mt _ hr))
        have rh := List.mem_filter.mp (hsub row (mh ..))
        have hval := (good row rh.1).2.2.2
        have hfit : value row < 256 := (Nat.mod_lt _ (by decide)).trans (by decide : 211 < 256)
        have hlookup := gw ⟨0, packed⟩ n row.label (value row) 0 hfit
        by_cases he : n = row.label
        · left
          rw [show write packed row = W packed row.label (value row) by rfl,
            hlookup, if_pos he, hval, he]
        · simp only [List.mem_cons] at hex
          rcases hex with heold | ⟨r, (rfl | hr), heq⟩
          · exact Or.inl (by simpa [write, hlookup, he] using heold)
          · exact (he heq.symm).elim
          · exact Or.inr ⟨r, hr, heq⟩
    change G ⟨0, b.saved.foldl write s.packed⟩ n = (h n).val
    rw [hruns.2]
    apply fold filtered s.packed (λ _ h ↦ h)
    rcases hknown with ho | ⟨r, hr, hEq⟩
    · exact Or.inl ((hst.1 _ ho).2.2 hnsmall)
    · exact Or.inr ⟨r, List.mem_filter.mpr ⟨hr, (hEq ▸ hnsmall : store r.label = true)⟩, hEq⟩
  · intro v hv
    change (s.used ||| SM (LM s b.runs) w).testBit v = true at hv
    rw [br, Bool.or_eq_true_iff] at hv
    rcases hv with ht | ht
    · obtain ⟨n, hn, hval⟩ := hst.2 v ht
      exact ⟨n, (mX ks b.linear).mpr (.inl hn), hval⟩
    · obtain ⟨r, hr, hval⟩ := smO hst h2 hmul hb hruns hw ht
      exact ⟨r.label, (mX ks b.linear).mpr (.inr ⟨r, hr, rfl⟩),
        (good r hr).2.2.2.symm.trans hval⟩

lemma bC {h : ℕ → ZMod 211} (h2 : h 2 = 1) (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    {b : B} {ks : List ℕ} {s : T} (hb : BR b ks)
    (hruns : RR b) (hst : TR h ks s) :
    ∃ next, pl (h b.prime).val b.higher
      (al s b (h b.prime).val) = some next ∧
        TR h (XL ks b.entries) next := by
  have hr := eA b.linear b.higher ks hb.2.2.1
  obtain ⟨out, hout, htrack⟩ := plC hinj hmul hb.1 b.higher
    (XL ks b.linear) _ hr (alC hst h2 hmul hb hruns)
  exact ⟨out, hout, by simpa only [B.entries, xA] using htrack⟩

lemma shC {h : ℕ → ZMod 211} (h2 : h 2 = 1) (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a * b ≤ 211 → h (a * b) = h a + h b)
    (bs : List B) (ks : List ℕ) (s : T) (hReady : BsR bs ks)
    (hruns : ∀ b ∈ bs, RR b) (hst : TR h ks s) : sh bs s = true := by
  induction bs generalizing ks s with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨hBatch, hRest⟩ := hReady
    have hbr := hruns b (mh ..)
    have hAllow := foC hst h2 hinj hmul hBatch hbr
    have hnz : sn (fo s b.runs) 0 = false := by
      cases he : sn (fo s b.runs) 0 with
      | false => rfl
      | true => simp [eb he] at hAllow
    obtain ⟨out, hout, htrack⟩ := bC h2 hinj hmul hBatch hbr hst
    have ha : am 8 0 (fo s b.runs) (λ w ↦
        match pl w b.higher (al s b w) with
        | none => false
        | some next => sh rest next) = true := by
      apply amC (w := (h b.prime).val)
        ((vl (h b.prime)).trans (by decide : 211 < 2 ^ 8)) hAllow
      simpa only [zero_add, hout] using ih _ _ hRest (λ r hr ↦ hruns r (mt _ hr)) htrack
    rw [sh, fE, fE]
    cases s
    simpa only [hnz, iN, fE, al, Nat.lor_eq] using ha

lemma bat {a b w : ℕ} (ha : a.testBit w = true) (hb : b.testBit w = true) :
    (bn a b).testBit w = true := by
  rw [Nat.land_eq, ba, ha, hb]
  rfl

lemma cbS {s : T} {b : B} {h : ℕ → ZMod 211} {ks : List ℕ}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hb : BR b ks) (hr : RR b)
    (hm1 : (1,5) ∈ b.runs) (hm3 : (3,3) ∈ b.runs)
    (hm5 : (5,2) ∈ b.runs) (hm7 : (7,2) ∈ b.runs) (hm15 : (15,1) ∈ b.runs) :
    (caS (pf s.used) (G s 1) (G s 3)
      (G s 5) (G s 7) (G s 15)).testBit (h b.prime).val = true := by
  have bound : fu.testBit (h b.prime).val = true := by
    rw [eF, lb, decide_eq_true (vl (h b.prime))]
  exact bat (bat bound (rfF hst h2 hinj hmul hb hr hm1))
    (bat (rfF hst h2 hinj hmul hb hr hm3)
      (bat (rfF hst h2 hinj hmul hb hr hm5)
        (bat (rfF hst h2 hinj hmul hb hr hm7) (rfF hst h2 hinj hmul hb hr hm15))))

lemma caE (free x3 x5 x7 x15 : ℕ) :
    ca free (w2 free) x3 x5 x7 x15 = caS free 0 x3 x5 x7 x15 := rfl

lemma cb {s : T} {b : B} {h : ℕ → ZMod 211} {ks : List ℕ}
    (hst : TR h ks s) (h2 : h 2 = 1) (hz : G s 1 = 0)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hb : BR b ks) (hr : RR b)
    (hm1 : (1,5) ∈ b.runs) (hm3 : (3,3) ∈ b.runs)
    (hm5 : (5,2) ∈ b.runs) (hm7 : (7,2) ∈ b.runs) (hm15 : (15,1) ∈ b.runs) :
    (ca (pf s.used) (w2 (pf s.used)) (G s 3)
      (G s 5) (G s 7) (G s 15)).testBit (h b.prime).val = true := by
  have he : ca (pf s.used) (w2 (pf s.used)) (G s 3)
      (G s 5) (G s 7) (G s 15) =
      caS (pf s.used) (G s 1) (G s 3) (G s 5)
        (G s 7) (G s 15) :=
    (caE _ _ _ _ _).trans (congrArg (λ x ↦
      caS (pf s.used) x (G s 3) (G s 5)
        (G s 7) (G s 15)) hz.symm)
  exact (congrArg (λ m : ℕ => m.testBit (h b.prime).val) he).trans
    (cbS hst h2 hinj hmul hb hr hm1 hm3 hm5 hm7 hm15)

lemma f11 (s : T) (hz : G s 1 = 0)
    {w : ℕ} (hw : w < 211) :
    let lin := s.used ||| SM (LM s p11.runs) w
    let square := (w+w) % 211
    pl w p11.higher (al s p11 w) =
      (bif lin.testBit square then none else
        some ⟨lin ||| (1 <<< square), W s.packed 11 w⟩) := by
  have hw' : w < 256 := hw.trans (by decide)
  have hpacked : wl s p11.saved w = W s.packed 11 w := by
    change W s.packed 11 ((G s 1 + w) % 211) = _
    rw [hz, zero_add, ml hw]
  have write : al s p11 w =
      ⟨s.used ||| SM (LM s p11.runs) w, W s.packed 11 w⟩ :=
    congrArg (λ p ↦ (⟨s.used ||| SM (LM s p11.runs) w, p⟩ : T)) hpacked
  have hread {u : ℕ} : G ⟨u, W s.packed 11 w⟩ 1 = 0 := by
    rw [gw s 1 11 w u hw', if_neg (by decide : (1:ℕ) ≠ 11), hz]
  rw [write]
  have shape : p11.higher = [⟨121,1,2⟩] := rfl
  rw [shape, pl, fE]
  have hval : Nat.mod (Nat.add (G ⟨s.used ||| SM (LM s p11.runs) w,
        W s.packed 11 w⟩ 1) (Nat.mul 2 w)) 211 = (w + w) % 211 := by
    change (G _ 1 + 2*w) % 211 = _
    rw [hread, zero_add, two_mul]
  have nv : store 121 = false := by decide +kernel
  simp only [hval, nv, iN, pl, eB, Nat.lor_eq, se]

lemma f13 (s : T) (hz : G s 1 = 0) (w : ℕ) :
    let lin := s.used ||| SM (LM s p13.runs) w
    let square := (w+w) % 211
    pl w p13.higher (al s p13 w) =
      (bif lin.testBit square then none else some ⟨lin ||| (1 <<< square), s.packed⟩) := by
  have write : al s p13 w =
      ⟨s.used ||| SM (LM s p13.runs) w, s.packed⟩ := rfl
  rw [write]
  have shape : p13.higher = [⟨169,1,2⟩] := rfl
  rw [shape, pl, fE]
  have hval : Nat.mod (Nat.add (G ⟨s.used ||| SM (LM s p13.runs) w,
        s.packed⟩ 1) (Nat.mul 2 w)) 211 = (w + w) % 211 := by
    change (G s 1 + 2*w) % 211 = _
    rw [hz, zero_add, two_mul]
  have nv : store 169 = false := by decide +kernel
  simp only [hval, nv, iN, pl, eB, Nat.lor_eq, se]

lemma swC {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    {b : B} {next : T → Bool}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hb : BR b ks) (hr : RR b)
    (hnext : ∀ out, TR h (XL ks b.entries) out → next out = true) :
    sw b s next = true := by
  obtain ⟨out, hstep, hout⟩ := bC h2 hinj hmul hb hr hst
  unfold sw
  simp only [fE]
  cases s
  apply amC (w := (h b.prime).val)
    ((vl (h b.prime)).trans (by decide : 211 < 2^8))
    (foC hst h2 hinj hmul hb hr)
  rw [zero_add]
  change (match pl (h b.prime).val b.higher (al _ b (h b.prime).val) with
    | none => false
    | some y => next y) = true
  rw [hstep]
  exact hnext out hout

lemma nSq {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    {b : B} (hb : BR b ks) (hr : RR b)
    (hn : ∀ row ∈ b.linear, row.cofactor ≠ b.prime) :
    (LM s b.runs).testBit (h b.prime).val = false := by
  cases he : (LM s b.runs).testBit (h b.prime).val with
  | false => rfl
  | true =>
    obtain ⟨row, hrow, hv⟩ := lmO hst h2 hmul hb hr he
    obtain ⟨_, hmem, hsmall, _, _, _, _⟩ := hb.2.2.2 row hrow
    obtain ⟨hp, hle, hval⟩ := hst.1 _ hmem
    rw [hval hsmall] at hv
    have hc := hinj ⟨by omega, hle⟩ ⟨by have := hb.1; omega, hb.2.1⟩ (ZMod.val_injective _ hv)
    exact (hn row hrow hc).elim

lemma cqC (used mask w : ℕ) (next : ℕ → Bool)
    (free : (used ||| SM mask w).testBit ((w+w)%211) = false)
    (maskFree : mask.testBit w = false) :
    cq used mask w next = next (used ||| SM mask w ||| (1 <<< ((w+w)%211))) := by
  rw [br, Bool.or_eq_false_iff] at free
  unfold cq
  simp only [fE, eB, Nat.lor_eq, se, m2]
  change (bif used.testBit ((w+w)%211) || mask.testBit w then false else _) = _
  rw [free.1, maskFree]
  rfl

lemma twB {u v n w : ℕ} (he : u = v)
    (hb : (u >>> n).testBit w = true) : (v >>> n).testBit w = true :=
  (congrArg (λ x ↦ (x >>> n).testBit w) he).symm.trans hb

lemma r1 (u : ℕ) : rwM u 1 = u := rfl
lemma r2 (u : ℕ) : rwM u 2 = w2 u := rfl

lemma c11 {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (hz : G s 1 = 0) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hb : BR p13 ks)
    (hbTail : BsR (batches.drop 6) (XL ks p13.entries))
    (hrTail : ∀ b ∈ batches.drop 6, RR b) :
    s11 s (G s 3) (G s 5)
      (G s 7) (G s 9) (G s 15) (G s 11) = true := by
  have hr : RR p13 := by decide +kernel
  let w := (h p13.prime).val
  have hw : w < 211 := vl _
  let lin := s.used ||| SM (LM s p13.runs) w
  let q := (w+w) % 211
  let dest : T := ⟨lin ||| (1 <<< q), s.packed⟩
  obtain ⟨out, hp, ht⟩ := bC h2 hinj hmul hb hr hst
  have form : (bif lin.testBit q then none else some dest) = some out :=
    (f13 s hz w).symm.trans hp
  have guard : lin.testBit q = false := by
    cases e : lin.testBit q with
    | false => rfl
    | true => simp only [e, iT, reduceCtorEq] at form
  have ht' : TR h (XL ks p13.entries) dest := by
    have e : dest = out := Option.some.inj (by simpa only [guard, iN] using form)
    exact e.symm ▸ ht
  have hcommon := cb hst h2 hz hinj hmul hb hr
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have extra9 := twB (r1 _)
    (rfF hst h2 hinj hmul hb hr (r := (9,1)) (by decide))
  have extra11 := twB (r1 _)
    (rfF hst h2 hinj hmul hb hr (r := (11,1)) (by decide))
  have hbit := bat hcommon (bat extra9 extra11)
  unfold s11
  simp only [fE]
  apply amC (w := w) (hw.trans (by decide : 211 < 2^8)) hbit
  have hno := nSq hst h2 hinj hmul hb hr (by decide +kernel)
  rw [zero_add, eq13, cqC _ _ _ _ guard hno]
  exact shC h2 hinj hmul _ _ dest hbTail hrTail ht'

lemma cs7 {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h1 : h 1 = 0) (h2 : h 2 = 1) (hmem1 : 1 ∈ ks)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hb11 : BR p11 ks)
    (hb13 : BR p13 (XL ks p11.entries))
    (hbTail : BsR (batches.drop 6)
      (XL (XL ks p11.entries) p13.entries))
    (hrTail : ∀ b ∈ batches.drop 6, RR b) : s7S s = true := by
  have hr11 : RR p11 := by decide +kernel
  have hz : G s 1 = 0 := by
    rw [(hst.1 1 hmem1).2.2 (by decide), h1, ZMod.val_zero]
  let w := (h p11.prime).val
  have hw : w < 211 := vl _
  let lin := s.used ||| SM (LM s p11.runs) w
  let sq := (w+w) % 211
  let dest : T := ⟨lin ||| (1 <<< sq), W s.packed 11 w⟩
  obtain ⟨out, hp, ht⟩ := bC h2 hinj hmul hb11 hr11 hst
  have form : (bif lin.testBit sq then none else some dest) = some out :=
    (f11 s hz hw).symm.trans hp
  have guard : lin.testBit sq = false := by
    cases e : lin.testBit sq with
    | false => rfl
    | true => simp only [e, iT, reduceCtorEq] at form
  have ht' : TR h (XL ks p11.entries) dest := by
    have e : dest = out := Option.some.inj (by simpa only [guard, iN] using form)
    exact e.symm ▸ ht
  have read11 (n : ℕ) : G dest n = if n = 11 then w else G s n :=
    gw s n 11 w _ (hw.trans (by decide))
  have readOld (n : ℕ) (hne : n ≠ 11) : G dest n = G s n := by
    rw [read11, if_neg hne]
  have hz' : G dest 1 = 0 := (readOld 1 (by decide)).trans hz
  have new11 : G dest 11 = w := by rw [read11, if_pos rfl]
  have hcommon := cb hst h2 hz hinj hmul hb11 hr11
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have extra9 := twB (r2 _)
    (rfF hst h2 hinj hmul hb11 hr11 (r := (9,2)) (by decide))
  have hbit := bat hcommon extra9
  unfold s7S
  simp only [fE]
  cases s
  dsimp only
  apply amC (w := w) (hw.trans (by decide : 211 < 2^8)) hbit
  have hno := nSq hst h2 hinj hmul hb11 hr11 (by decide +kernel)
  rw [zero_add, eq11, cqC _ _ _ _ guard hno]
  have hnext := c11 ht' hz' h2 hinj hmul hb13 hbTail hrTail
  rw [readOld 3 (by decide), readOld 5 (by decide), readOld 7 (by decide),
    readOld 9 (by decide), readOld 15 (by decide), new11] at hnext
  exact hnext

lemma cs5 {h : ℕ → ZMod 211} {ks : List ℕ} {s : T}
    (hst : TR h ks s) (h2 : h 2 = 1)
    (hinj : Inj h (ic 1 211))
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ 211 → h (a*b) = h a + h b)
    (hknown1 : 1 ∈ ks) (hknown3 : 3 ∈ ks)
    (hb : BR p7 ks)
    (hbHigh : BR hi7 (XL ks p7.linear))
    (hnext : ∀ out, TR h (XL ks p7.entries) out → searchAfterSeven out = true) :
    searchAfterFive s = true := by
  have hr : RR p7 := by decide +kernel
  have hrHigh : RR hi7 := by decide +kernel
  let w := (h p7.prime).val
  let linear := al s p7 w
  let square := (h hi7.prime).val
  have hsq : square = (w+w) % 211 := by
    change (h 49).val = ((h 7).val + (h 7).val) % 211
    rw [show h 49 = h 7 + h 7 from hmul 7 7 (by decide) (by decide) (by decide), ← ZMod.val_natCast]
    push_cast
    simp
  let highMask := SM (LM linear hi7.runs) square
  have hstLin : TR h (XL ks p7.linear) linear :=
    alC hst h2 hmul hb hr
  have same (n : ℕ) (hn : n ∈ ks) (hs : store n = true) :
      G linear n = G s n :=
    ((hstLin.1 n ((mX ks p7.linear).mpr (.inl hn))).2.2 hs).trans
      ((hst.1 n hn).2.2 hs).symm
  have high_eq : LM s hi7.runs = LM linear hi7.runs := by
    let f (x y : ℕ) := pm (bo (bo 0 (sl 7 x)) (sl 1 y))
    change f (G s 1) (G s 3) = f (G linear 1) (G linear 3)
    rw [same 1 hknown1 (by decide), same 3 hknown3 (by decide)]
  have hdisjoint : bn linear.used highMask = 0 := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.land_eq, ba]
    cases hv : highMask.testBit v with
    | false => simp
    | true =>
      obtain ⟨r, hrMem, hval⟩ := smO hstLin h2 hmul hbHigh hrHigh (vl _) hv
      obtain ⟨hexp, hmem, hsmall, hfresh, hpos, hbound, e⟩ := hbHigh.2.2.2 r hrMem
      have e' : hi7.prime ^ r.exponent * r.cofactor = r.label := by rwa [hexp, pow_one]
      have hv' := ev hmul hstLin r hbHigh.1 hmem hsmall e' hbound
      simp only [hexp, one_mul] at hv'
      rw [← hval, hv', noC h hinj hstLin hpos hbound hfresh]
      simp
  have hstOut : TR h (XL (XL ks p7.linear) hi7.linear)
      (al linear hi7 square) := alC hstLin h2 hmul hbHigh hrHigh
  have hknown : XL (XL ks p7.linear) hi7.linear =
      XL ks p7.entries := by
    rw [B.entries, xA]
    rfl
  rw [hknown] at hstOut
  unfold searchAfterFive
  simp only [fE]
  obtain ⟨used, packed⟩ := s
  dsimp only
  apply amC (w := w) ((vl (h p7.prime)).trans (by decide : 211 < 2^8))
    (foC hst h2 hinj hmul hb hr)
  rw [zero_add]
  change (bif sn (bn linear.used
      (SM (LM ⟨used, packed⟩ hi7.runs) ((w+w)%211))) 0 then
      searchAfterSeven ⟨linear.used ||| SM (LM ⟨used, packed⟩ hi7.runs) ((w+w)%211),
        linear.packed⟩ else false) = true
  rw [high_eq, ← hsq, hdisjoint, Nat.beq_refl, iT]
  exact hnext _ hstOut

lemma vb : BsR batches [1] := by decide +kernel

lemma vr : ∀ b ∈ batches, RR b := by decide +kernel

lemma fs3 (h : ℕ → ZMod 211) (hl : IL 211 h) (h2 : h 2 = 1) :
    searchFor3 (h 3).val = true := by
  obtain ⟨hinj, h1, hmul⟩ := hl
  let two := batches.head!
  let three := batches.tail.head!
  let five := (batches.drop 2).head!
  let beforeThree := XL [1] two.entries
  let beforeFive := XL beforeThree three.entries
  let beforeSeven := XL beforeFive five.entries
  let beforeEleven := XL beforeSeven p7.entries
  have readyTwo : BR two [1] := vb.1
  have readyThree : BR three beforeThree := vb.2.1
  have readyFive : BR five beforeFive := vb.2.2.1
  have readySeven : BR p7 beforeSeven := vb.2.2.2.1
  have readyEleven : BR p11 beforeEleven := vb.2.2.2.2.1
  have readyThirteen : BR p13 (XL beforeEleven p11.entries) :=
    vb.2.2.2.2.2.1
  have readyTail : BsR (batches.drop 6)
      (XL (XL beforeEleven p11.entries) p13.entries) :=
    vb.2.2.2.2.2.2
  obtain ⟨s2, hs2, ht2⟩ := plC hinj hmul readyTwo.1 two.entries [1] ini
    readyTwo.2.2.1 (iR h1)
  obtain ⟨s3, hs3, ht3⟩ := plC hinj hmul readyThree.1 three.entries beforeThree s2
    readyThree.2.2.1 ht2
  have hst : fs = some s2 := by
    change pl (h 2).val two.entries ini = some s2 at hs2
    have hone : (1 : ZMod 211).val = 1 := rfl
    simpa only [h2, hone, fs, two] using hs2
  have hs3' : pl (h 3).val batches.tail.head!.entries s2 = some s3 := hs3
  unfold searchFor3
  rw [hst]
  simp only [Option.bind_some, hs3']
  apply swC ht3 h2 hinj hmul readyFive (by decide +kernel)
  intro s5 ht5
  have readyHigh : BR hi7 (XL beforeSeven p7.linear) := by decide +kernel
  apply cs5 ht5 h2 hinj hmul (by decide +kernel) (by decide +kernel) readySeven readyHigh
  intro s7 ht7
  have hm : 1 ∈ beforeEleven := by decide +kernel
  exact (es7 s7).trans
    (cs7 ht7 h1 h2 hm hinj hmul readyEleven readyThirteen readyTail
      (λ b hb ↦ vr b (List.mem_of_mem_drop hb)))

lemma pr2 : Nat.Prime 211 := by norm_num

lemma nl (h : ℕ → ZMod 211) (hl : IL 211 h) :
    ∃ g : ℕ → ZMod 211, IL 211 g ∧ g 2 = 1 := by
  have hp : Fact (Nat.Prime 211) := ⟨pr2⟩
  have ht : h 2 ≠ 0 := by
    intro he
    have e : (2 : ℕ) = 1 := hl.1 (by decide) (by decide) (he.trans hl.2.1.symm)
    omega
  let g (n : ℕ) := (h 2)⁻¹ * h n
  refine ⟨g, ⟨?_, by simp [g, hl.2.1], ?_⟩, ?_⟩
  · intro a ha b hb he
    exact hl.1 ha hb (mul_left_cancel₀ (inv_ne_zero ht) he)
  · intro a b ha hb hprod
    simp [g, hl.2.2 a b ha hb hprod, mul_add]
  · exact inv_mul_cancel₀ ht

lemma dc (certificate : ∀ w : ℕ, w < 211 → searchFor3 w = false) :
    ¬ (∀ n : ℕ, 1 ≤ n → ∃ c : ℕ+ → Fin n, ∀ a : ℕ+,
      iF (λ i : Fin n => c (a * ⟨i.val + 1, Nat.succ_pos _⟩))) := by
  intro h
  obtain ⟨c, hc⟩ := h 211 (by decide)
  obtain ⟨l, hl⟩ := lc pr2 c hc
  obtain ⟨g, hg, h2⟩ := nl l hl
  have he := fs3 g hg h2
  have hf := certificate (g 3).val (vl _)
  exact Bool.noConfusion (hf.symm.trans he)

abbrev CK (k : ℕ) := ∀ w < k, searchFor3 w = false

/-- Check the same finite cases twelve at a time to keep kernel memory bounded. -/
lemma EC {j k : ℕ} (earlier : CK j)
    (next : ∀ w, j ≤ w → w < k → searchFor3 w = false := by
      intro w lo hi
      interval_cases w <;> decide +kernel) :
    CK k := by
  intro w hw
  exact (lt_or_ge w j).elim (earlier w) λ h ↦ next w h hw

lemma ok0 : CK 0 := by intro w hw; omega

set_option maxHeartbeats 3300000 in
lemma ok12 : CK 12 :=
  EC ok0

set_option maxHeartbeats 3300000 in
lemma ok24 : CK 24 :=
  EC ok12

set_option maxHeartbeats 3300000 in
lemma ok36 : CK 36 :=
  EC ok24

set_option maxHeartbeats 3300000 in
lemma ok48 : CK 48 :=
  EC ok36

set_option maxHeartbeats 3300000 in
lemma ok60 : CK 60 :=
  EC ok48

set_option maxHeartbeats 3300000 in
lemma ok72 : CK 72 :=
  EC ok60

set_option maxHeartbeats 3300000 in
lemma ok84 : CK 84 :=
  EC ok72

set_option maxHeartbeats 3300000 in
lemma ok96 : CK 96 :=
  EC ok84

set_option maxHeartbeats 3300000 in
lemma ok108 : CK 108 :=
  EC ok96

set_option maxHeartbeats 3300000 in
lemma ok120 : CK 120 :=
  EC ok108

set_option maxHeartbeats 3300000 in
lemma ok132 : CK 132 :=
  EC ok120

set_option maxHeartbeats 3300000 in
lemma ok144 : CK 144 :=
  EC ok132

set_option maxHeartbeats 3300000 in
lemma ok156 : CK 156 :=
  EC ok144

set_option maxHeartbeats 3300000 in
lemma ok168 : CK 168 :=
  EC ok156

set_option maxHeartbeats 3300000 in
lemma ok180 : CK 180 :=
  EC ok168

set_option maxHeartbeats 3300000 in
lemma ok192 : CK 192 :=
  EC ok180

set_option maxHeartbeats 3300000 in
lemma ok204 : CK 204 :=
  EC ok192

set_option maxHeartbeats 3300000 in
lemma ok211 : CK 211 :=
  EC ok204

lemma result : ¬ (type_of% @OMA.S_mo_26358.main) :=
  dc ok211

end OMA.RainbowCascade

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26358.main) := OMA.RainbowCascade.result
