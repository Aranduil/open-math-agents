import OMAStatements.S_mo_277642
import Mathlib

namespace Skew

open Function Module

noncomputable section

inductive Word where
  | zero | one | par | rev | left | right | last
  | add (a b : Word)
  | neg (a : Word)
  | mul (a b : Word)
  deriving Countable

def Word.ev {A : Type} [Ring A] (t r : A) (y : A × A) (z : A) : Word → A
  | .zero => 0
  | .one => 1
  | .par => t
  | .rev => r
  | .left => y.1
  | .right => y.2
  | .last => z
  | .add a b => ev t r y z a + ev t r y z b
  | .neg a => -ev t r y z a
  | .mul a b => ev t r y z a * ev t r y z b

def Word.diff {A : Type} [Ring A] (t r : A) (y : A × A) (z h : A) : Word → A
  | .last => h
  | .add a b => diff t r y z h a + diff t r y z h b
  | .neg a => -diff t r y z h a
  | .mul a b => diff t r y z h a * ev t r y z b + ev t r y z a * diff t r y z h b
  | _ => 0

structure Spec where
  I : Type
  fin : Fintype I
  w : I → Word
  n : I → ℕ

instance (S : Spec) : Fintype S.I := S.fin

def start : Spec := ⟨Empty, inferInstance, Empty.elim, Empty.elim⟩

def Spec.push (S : Spec) (w : Word) (n : ℕ) : Spec where
  I := Option S.I
  fin := inferInstance
  w := fun i => i.elim w S.w
  n := fun i => i.elim n S.n

variable {K : Type} [Field K]

structure Arena (K : Type) [Field K] where
  A : Type
  dr : DivisionRing A
  alg : Algebra K A
  fd : FiniteDimensional K A

instance (B : Arena K) : DivisionRing B.A := B.dr
instance (B : Arena K) : Algebra K B.A := B.alg
instance (B : Arena K) : FiniteDimensional K B.A := B.fd

def Generates (B : Arena K) (y : B.A × B.A) : Prop :=
  Algebra.adjoin K ({y.1, y.2} : Set B.A) = ⊤

def Full (B : Arena K) : Prop :=
  (∃ y, Generates B y) ∧
  ∀ L : B.A →ₗ[K] B.A, ∃ (m : ℕ) (a b : Fin m → B.A),
    ∀ h, L h = ∑ i, a i * h * b i

def commMap (B : Arena K) (s : B.A) : B.A →ₗ[K] B.A :=
  LinearMap.mulLeft K s - LinearMap.mulRight K s

structure Growth (t : K) (A B : Arena K) where
  J : Type
  fin : Fintype J
  emb : A.A →ₐ[K] B.A
  coord : B.A ≃ₗ[K] (J → A.A)
  left : ∀ a b j, coord (emb a * b) j = a * coord b j
  right : ∀ b a j, coord (b * emb a) j = coord b j * a
  s : B.A
  n : ℕ
  pos : 0 < n
  eqn : s ^ n = algebraMap K B.A t
  dim : finrank K (LinearMap.ker (commMap B s)) < Fintype.card J

instance {t : K} {A B : Arena K} (G : Growth t A B) : Fintype G.J := G.fin

structure Supply (K : Type) [Field K] (t : K) where
  ok : Arena K → Prop
  first : ∃ A, ok A
  full : ∀ A, ok A → Full A
  grow : ∀ A, ok A → ∃ B, ok B ∧ Nonempty (Growth t A B)

structure Point (S : Spec) (B : Arena K) where
  y : B.A × B.A
  z : B.A
  s : S.I → B.A
  u : S.I → B.A

variable {S : Spec} {A B : Arena K}

def Point.val (p : Point S B) (t : K) : Word → B.A :=
  Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) p.y p.z

def Point.dv (p : Point S B) (t : K) (h : B.A) : Word → B.A :=
  Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹) p.y p.z h

def Solves (t : K) (p : Point S B) : Prop :=
  ∀ i, p.s i ^ S.n i = algebraMap K B.A t ∧ p.u i ≠ 0 ∧
    p.val t (S.w i) * p.u i = p.u i * p.s i

def response (t : K) (p : Point S B) (h : B.A) (v : S.I → B.A) (i : S.I) : B.A :=
  p.dv t h (S.w i) * p.u i + p.val t (S.w i) * v i - v i * p.s i

def Regular (t : K) (p : Point S B) {E : Type} [AddCommGroup E] [Module K E]
    (L : B.A →ₗ[K] E) : Prop :=
  ∀ (b : S.I → B.A) (e : E), ∃ h v, response t p h v = b ∧ L h = e

def Live (t : K) (p : Point S B) : Prop :=
  Solves t p ∧ ∃ l : B.A →ₗ[K] K, Regular t p l

def Feasible {t : K} (D : Supply K t) (S : Spec) : Prop :=
  ∃ B, D.ok B ∧ ∃ p : Point S B, Live t p

def Holds {t : K} (D : Supply K t) (S : Spec) (P : ∀ B : Arena K, (Word → B.A) → Prop) : Prop :=
  ∀ B, D.ok B → ∀ p : Point S B, Live t p → P B (p.val t)

def Stronger {t : K} (D : Supply K t) (S' S : Spec) : Prop :=
  ∀ P, Holds D S P → Holds D S' P

def lifted {t : K} (G : Growth t A B) (p : Point S A) : Point S B :=
  ⟨(G.emb p.y.1, G.emb p.y.2), G.emb p.z, fun i => G.emb (p.s i), fun i => G.emb (p.u i)⟩

lemma lifted_val {t : K} (G : Growth t A B) (p : Point S A) (w : Word) :
    (lifted G p).val t w = G.emb (p.val t w) := by
  unfold Point.val
  induction w <;> simp_all [Word.ev, lifted, G.emb.commutes]

lemma lifted_dv {t : K} (G : Growth t A B) (p : Point S A) (w : Word) (h : B.A) (j : G.J) :
    G.coord ((lifted G p).dv t h w) j = p.dv t (G.coord h j) w := by
  have he := lifted_val G p
  unfold Point.val at he
  unfold Point.dv
  induction w <;> simp only [Word.diff, G.left, G.right, map_zero, map_add, map_neg, Pi.zero_apply, Pi.add_apply, Pi.neg_apply, *]

lemma amplify {t : K} (G : Growth t A B) (p : Point S A) (hp : Live t p) :
    ∃ (q : Point S B) (L : B.A →ₗ[K] (G.J → K)), Solves t q ∧ Regular t q L ∧
      ∀ f, q.val t f = G.emb (p.val t f) := by
  obtain ⟨hs, l, hl⟩ := hp
  let L : B.A →ₗ[K] (G.J → K) := LinearMap.pi (fun j =>
    l.comp ((LinearMap.proj j).comp G.coord.toLinearMap))
  refine ⟨lifted G p, L, ?_, ?_, lifted_val G p⟩
  · intro i
    obtain ⟨hn, hu, hw⟩ := hs i
    refine ⟨?_, ?_, ?_⟩
    · change G.emb (p.s i) ^ S.n i = _
      rw [← map_pow, hn, G.emb.commutes]
    · intro hh
      exact hu (G.emb.injective (hh.trans (map_zero G.emb).symm))
    · rw [lifted_val]
      change G.emb _ * G.emb _ = G.emb _ * G.emb _
      rw [← map_mul, ← map_mul, hw]
  · intro b e
    choose h v hh hv using fun j : G.J => hl (fun i => G.coord (b i) j) (e j)
    refine ⟨G.coord.symm h, fun i => G.coord.symm (fun j => v j i), ?_, ?_⟩
    · funext i
      apply G.coord.injective
      funext j
      unfold response
      rw [lifted_val]
      change G.coord (_ * G.emb (p.u i) + G.emb _ * _ - _ * G.emb (p.s i)) j = _
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, G.left, G.right,
        lifted_dv, LinearEquiv.apply_symm_apply]
      exact congrFun (hh j) i
    · funext j
      change l (G.coord (G.coord.symm h) j) = _
      rw [G.coord.apply_symm_apply]
      exact hv j

lemma splitOutputs {t : K} (G : Growth t A B) :
    ∃ (P : (G.J → K) →ₗ[K] B.A) (r : (G.J → K) →ₗ[K] K),
      ∀ (b : B.A) (e : K), ∃ a v, P a + commMap B G.s v = b ∧ r a = e := by
  let C := commMap B G.s
  let W := LinearMap.range C
  have hdim : finrank K ((B.A ⧸ W) × K) ≤ finrank K (G.J → K) := by
    rw [finrank_prod, finrank_pi, finrank_self]
    have h₁ : finrank K (B.A ⧸ W) + finrank K W = finrank K B.A :=
      W.finrank_quotient_add_finrank
    have h₂ : finrank K W + finrank K (LinearMap.ker C) = finrank K B.A :=
      C.finrank_range_add_finrank_ker
    have h₃ : finrank K (LinearMap.ker C) < Fintype.card G.J := G.dim
    omega
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨q, hq⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨u, hu⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  let P := u.comp ((LinearMap.fst K (B.A ⧸ W) K).comp q)
  let r := (LinearMap.snd K (B.A ⧸ W) K).comp q
  refine ⟨P, r, ?_⟩
  intro b e
  let a := i (W.mkQ b, e)
  have hqa : q a = (W.mkQ b, e) := LinearMap.congr_fun hq _
  have hP : W.mkQ (P a) = W.mkQ b := by
    change W.mkQ (u (q a).1) = _
    rw [hqa]
    exact LinearMap.congr_fun hu _
  have hmem : b - P a ∈ W := (Submodule.Quotient.eq W).mp hP.symm
  obtain ⟨v, hv⟩ := hmem
  refine ⟨a, v, ?_, ?_⟩
  · change P a + C v = _
    rw [hv]
    abel
  · change (q a).2 = _
    rw [hqa]

lemma forget {t : K} (D : Supply K t) (S : Spec) (w : Word) (n : ℕ) :
    Stronger D (S.push w n) S := by
  rintro P h B hB q ⟨hs, l, hl⟩
  let p : Point S B := ⟨q.y, q.z, fun i => q.s (some i), fun i => q.u (some i)⟩
  apply h B hB p
  refine ⟨fun i => hs (some i), l, ?_⟩
  intro b e
  obtain ⟨h', v, hv, he⟩ := hl (fun i : Option S.I => i.elim 0 b) e
  exact ⟨h', fun i => v (some i), funext (fun i => congrFun hv (some i)), he⟩

def wordPow (w : Word) : ℕ → Word
  | 0 => .one
  | n + 1 => .mul w (wordPow w n)

lemma wordPow_val (p : Point S B) (t : K) (w : Word) (n : ℕ) :
    p.val t (wordPow w n) = (p.val t w) ^ n := by
  induction n with
  | zero => simp [wordPow, Point.val, Word.ev]
  | succ n ih =>
    change p.val t w * p.val t (wordPow w n) = _
    rw [ih, pow_succ']

lemma forceRightInv {t : K} (D : Supply K t) (ht : t ≠ 0) (S : Spec)
    (f g : Word) (n : ℕ) (hn : 0 < n) :
    ∃ w : Word, Holds D (S.push (.mul f g) n) (fun _ ev => ev f * ev w = 1) := by
  cases n with
  | zero => omega
  | succ k =>
    let w : Word := .mul f g
    refine ⟨.mul g (.mul (wordPow w k) .rev), ?_⟩
    intro B _ p hp
    obtain ⟨hs, hu, h⟩ := hp.1 none
    have h₁ : SemiconjBy (p.u none) (p.s none) (p.val t w) := h.symm
    have h₂ : p.val t w ^ (k + 1) = algebraMap K B.A t := by
      apply mul_right_cancel₀ hu
      rw [← (h₁.pow_right (k+1)).eq]
      change p.u none * p.s none ^ (k + 1) = _
      change p.s none ^ (k + 1) = _ at hs
      rw [hs, Algebra.commutes]
    change p.val t f * (p.val t g * (p.val t (wordPow w k) * algebraMap K B.A t⁻¹)) = 1
    rw [wordPow_val, ← mul_assoc, ← mul_assoc]
    change p.val t w * p.val t w ^ k * _ = 1
    rw [← pow_succ', h₂, ← map_mul, mul_inv_cancel₀ ht, map_one]

lemma initial {t : K} (D : Supply K t) : Feasible D start := by
  obtain ⟨A, hA⟩ := D.first
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : A.A) ≠ 0)
  refine ⟨A, hA, ⟨0, 0, 0, 0⟩, fun i => Empty.elim i, l, ?_⟩
  intro b e
  exact ⟨e • (1 : A.A), 0, funext (fun i => Empty.elim i), by simp [hl]⟩

def tailCon (R : ℕ → Type) [∀ i, Ring (R i)] : RingCon (∀ i, R i) where
  r a b := ∃ n, ∀ i ≥ n, a i = b i
  iseqv := by
    constructor
    · exact fun _ => ⟨0, fun _ _ => rfl⟩
    · rintro _ _ ⟨n, h⟩
      exact ⟨n, fun i hi => (h i hi).symm⟩
    · rintro _ _ _ ⟨n, h⟩ ⟨m, k⟩
      exact ⟨max n m, fun i hi => (h i (by omega)).trans (k i (by omega))⟩
  add' := by
    rintro a b c d ⟨n, h⟩ ⟨m, k⟩
    exact ⟨max n m, fun i hi => congrArg₂ (· + ·) (h i (by omega)) (k i (by omega))⟩
  mul' := by
    rintro a b c d ⟨n, h⟩ ⟨m, k⟩
    exact ⟨max n m, fun i hi => congrArg₂ (· * ·) (h i (by omega)) (k i (by omega))⟩

def madeRing {R : Type} [Ring R] (t r : R) (y : R × R) (z : R) : Subring R where
  carrier := Set.range (Word.ev t r y z)
  zero_mem' := ⟨.zero, rfl⟩
  one_mem' := ⟨.one, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨.add f g, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨.neg f, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨.mul f g, rfl⟩

lemma madeFiniteType {R : Type} [Ring R] (t r : R) (y : R × R) (z : R) :
    Algebra.FiniteType ℤ (madeRing t r y z) := by
  classical
  let D := madeRing t r y z
  let e (f : Word) : D := ⟨Word.ev t r y z f, f, rfl⟩
  let s : Finset D := {e .par, e .rev, e .left, e .right, e .last}
  let U := Algebra.adjoin ℤ (s : Set D)
  refine ⟨s, top_unique ?_⟩
  rintro ⟨x, f, rfl⟩ hxTop
  clear hxTop
  change e f ∈ U
  induction f with
  | zero => exact U.zero_mem
  | one => exact U.one_mem
  | add _ _ ih jh => exact U.add_mem ih jh
  | neg _ ih => exact U.neg_mem ih
  | mul _ _ ih jh => exact U.mul_mem ih jh
  | _ => apply Algebra.subset_adjoin; simp [s]

abbrev fromInverses (R : Type) [Ring R] [Nontrivial R] (hi : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) :
    DivisionRing R where
  __ := ‹Ring R›
  inv x :=
    letI := Classical.decEq R
    if h : x = 0 then 0 else (hi x h).choose
  mul_inv_cancel x hx := by
    classical
    change x * (if h : x = 0 then 0 else (hi x h).choose) = 1
    rw [dif_neg hx]
    exact (hi x hx).choose_spec
  inv_zero := dif_pos rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

lemma refute {R : Type} [Ring R] (t r : R) (y : R × R) (z : R)
    (ht : Injective fun i : ℕ => t ^ i)
    (hi : ∀ f, Word.ev t r y z f = 0 ∨ ∃ w, Word.ev t r y z f * Word.ev t r y z w = 1) :
    ¬ (type_of% @OMA.S_mo_277642.main) := by
  let D := madeRing t r y z
  let a : D := ⟨t, .par, rfl⟩
  have ha : Injective (fun i : ℕ => a ^ i) := by
    intro i j h
    apply ht
    simpa only [Subring.coe_pow] using congrArg (fun x : D => x.val) h
  have : Nontrivial D := nontrivial_of_ne (a ^ (0 : ℕ)) (a ^ (1 : ℕ))
    (fun h => Nat.zero_ne_one (ha h))
  have hi' : ∀ x : D, x ≠ 0 → ∃ b : D, x * b = 1 := by
    rintro ⟨x, f, rfl⟩ hx
    rcases hi f with h | ⟨w, hw⟩
    · exact (hx (Subtype.ext h)).elim
    · exact ⟨⟨_, w, rfl⟩, Subtype.ext hw⟩
  letI := fromInverses D hi'
  intro main
  have : Finite D := main D (madeFiniteType t r y z)
  have : Finite ℕ := Finite.of_injective _ ha
  exact not_finite ℕ

lemma word_map {R T : Type} [Ring R] [Ring T] (φ : R →+* T)
    (t r : R) (y : R × R) (z : R) (w : Word) :
    Word.ev (φ t) (φ r) (φ y.1, φ y.2) (φ z) w = φ (Word.ev t r y z w) := by
  induction w <;> simp [Word.ev, *]

lemma limitModel {t : K} (hpow : Injective fun i : ℕ => t ^ i)
    (S : ℕ → Spec) (B : ℕ → Arena K) (p : ∀ i, Point (S i) (B i))
    (hd : ∀ f, (∃ n, ∀ i ≥ n, (p i).val t f = 0) ∨
      ∃ w n, ∀ i ≥ n, (p i).val t f * (p i).val t w = 1) :
    ¬ (type_of% @OMA.S_mo_277642.main) := by
  let R := fun i => (B i).A
  let c := tailCon R
  let u : ∀ i, R i := fun i => algebraMap K (B i).A t
  let r : ∀ i, R i := fun i => algebraMap K (B i).A t⁻¹
  let y : (∀ i, R i) × (∀ i, R i) := (fun i => (p i).y.1, fun i => (p i).y.2)
  let z : ∀ i, R i := fun i => (p i).z
  have ev (f : Word) (i : ℕ) : Word.ev u r y z f i = (p i).val t f := by
    unfold Point.val
    induction f <;> first | rfl | simp only [Word.ev, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, *]
  apply refute (c.mk' u) (c.mk' r) (c.mk' y.1, c.mk' y.2) (c.mk' z)
  · intro i j h
    change c.mk' u ^ i = c.mk' u ^ j at h
    rw [← map_pow, ← map_pow] at h
    obtain ⟨n, hn⟩ := c.eq.mp h
    have e := hn n (by omega)
    apply hpow
    change t ^ i = t ^ j
    apply (algebraMap K (B n).A).injective
    rw [map_pow, map_pow]
    change (u ^ i) n = (u ^ j) n at e
    simpa only [Pi.pow_apply, u] using e
  · intro f
    rw [word_map c.mk' u r y z f]
    rcases hd f with ⟨n, hn⟩ | ⟨w, n, hn⟩
    · left
      refine (c.eq (a := Word.ev u r y z f) (b := 0)).mpr ?_
      exact ⟨n, fun i h => (ev f i).trans (hn i h)⟩
    · right
      refine ⟨w, ?_⟩
      rw [word_map c.mk' u r y z w, ← map_mul]
      refine (c.eq (a := Word.ev u r y z f * Word.ev u r y z w) (b := 1)).mpr ?_
      refine ⟨n, fun i h => ?_⟩
      change Word.ev u r y z f i * Word.ev u r y z w i = 1
      rw [ev, ev, hn i h]

lemma buildCounterexample {t : K} (D : Supply K t) (hpow : Injective fun i : ℕ => t ^ i)
    (step : ∀ S, Feasible D S → ∀ f : Word, ∃ S', Feasible D S' ∧ Stronger D S' S ∧
      (Holds D S' (fun _ ev => ev f = 0) ∨ ∃ w, Holds D S' (fun _ ev => ev f * ev w = 1))) :
    ¬ (type_of% @OMA.S_mo_277642.main) := by
  classical
  have : Nonempty Word := ⟨.one⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat Word
  let C := {S : Spec // Feasible D S}
  choose next hnext hstrong hdec using fun (s : C) (i : ℕ) => step s.val s.property (f i)
  let s : ℕ → C := Nat.rec ⟨start, initial D⟩ (fun i a => ⟨next a i, hnext a i⟩)
  have hstep (i : ℕ) : Stronger D (s (i+1)).val (s i).val := hstrong (s i) i
  have hle (i j : ℕ) (h : i ≤ j) : Stronger D (s j).val (s i).val := by
    induction j, h using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun P h => hstep j P (ih P h)
  have he (i : ℕ) : ∃ B, D.ok B ∧ ∃ p : Point (s i).val B, Live t p := (s i).property
  choose B hB p hp using he
  apply limitModel hpow (fun i => (s i).val) B p
  intro w
  obtain ⟨i, rfl⟩ := hf w
  rcases hdec (s i) i with hz | ⟨g, hg⟩
  · exact .inl ⟨i+1, fun j h => hle (i+1) j h (fun _ e => e (f i) = 0) hz
      (B j) (hB j) (p j) (hp j)⟩
  · exact .inr ⟨g, i+1, fun j h => hle (i+1) j h (fun _ e => e (f i) * e g = 1) hg
      (B j) (hB j) (p j) (hp j)⟩

end
noncomputable section
open Filter Topology

section

variable {K X P Y W : Type} [NontriviallyNormedField K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup P] [NormedSpace K P]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup W] [NormedSpace K W]

def Jet (K : Type) [NontriviallyNormedField K] [NormedSpace K X] [NormedSpace K P]
    [NormedSpace K Y] (F : P × X → Y) (d : P × X → X → Y) : Prop :=
  ∀ q, AnalyticAt K F q ∧ ∀ h, fderiv K F q (0,h) = d q h

variable {F G : P × X → Y} {d e : P × X → X → Y}

lemma Jet.const (y : Y) : Jet K (fun _ : P × X => y) (fun _ _ => 0) := by
  exact fun _ => ⟨analyticAt_const, fun h => by rw [fderiv_const_apply]; rfl⟩

lemma Jet.linear (L : P × X →L[K] Y) : Jet K L (fun _ h => L (0,h)) := by
  exact fun q => ⟨L.analyticAt q, fun h => by rw [L.fderiv]⟩

lemma Jet.add (hf : Jet K F d) (hg : Jet K G e) :
    Jet K (fun q => F q + G q) (fun q h => d q h + e q h) := by
  intro q
  refine ⟨(hf q).1.add (hg q).1, fun h => ?_⟩
  change fderiv K (F + G) q (0,h) = _
  rw [fderiv_add (hf q).1.differentiableAt (hg q).1.differentiableAt]
  exact congrArg₂ (· + ·) ((hf q).2 h) ((hg q).2 h)

lemma Jet.neg (hf : Jet K F d) : Jet K (fun q => -F q) (fun q h => -d q h) := by
  intro q
  refine ⟨(hf q).1.neg, fun h => ?_⟩
  change fderiv K (-F) q (0,h) = _
  rw [fderiv_neg]
  exact congrArg Neg.neg ((hf q).2 h)

lemma Jet.prod {G : P × X → W} {e : P × X → X → W} (hf : Jet K F d) (hg : Jet K G e) :
    Jet K (fun q => (F q, G q)) (fun q h => (d q h, e q h)) := by
  intro q
  refine ⟨(hf q).1.prod (hg q).1, fun h => ?_⟩
  rw [(hf q).1.differentiableAt.fderiv_prodMk (hg q).1.differentiableAt]
  exact congrArg₂ Prod.mk ((hf q).2 h) ((hg q).2 h)

lemma Jet.pi {I : Type} [Fintype I] {F : P × X → I → Y} {d : P × X → X → I → Y}
    (hf : ∀ i, Jet K (fun q => F q i) (fun q h => d q h i)) : Jet K F d := by
  intro q
  have hq : AnalyticAt K F q := analyticAt_pi_iff.mpr (fun i => (hf i q).1)
  refine ⟨hq, fun h => ?_⟩
  funext i
  have hi := (hf i q).2 h
  rw [fderiv_apply hq.differentiableAt i] at hi
  exact hi

lemma Jet.bilin {Z : Type} [NormedAddCommGroup Z] [NormedSpace K Z]
    {G : P × X → W} {e : P × X → X → W} (B : Y →L[K] W →L[K] Z)
    (hf : Jet K F d) (hg : Jet K G e) :
    Jet K (fun q => B (F q) (G q)) (fun q h => B (d q h) (G q) + B (F q) (e q h)) := by
  intro q
  refine ⟨(B.analyticAt_bilinear _).comp₂ (hf q).1 (hg q).1, fun h => ?_⟩
  rw [(B.hasFDerivAt_of_bilinear (hf q).1.differentiableAt.hasFDerivAt
    (hg q).1.differentiableAt.hasFDerivAt).fderiv]
  change B (F q) (fderiv K G q (0,h)) + B (fderiv K F q (0,h)) (G q) = _
  rw [(hf q).2, (hg q).2, add_comm]

variable [CompleteSpace K]

lemma surjOpen [FiniteDimensional K Y] :
    IsOpen {L : X →L[K] Y | Surjective L} := by
  have he : {L : X →L[K] Y | Surjective L} =
      {L : X →L[K] Y | ↑(finrank K Y) ≤ (L : X →ₗ[K] Y).rank} := by
    ext L
    let V := LinearMap.range (L : X →ₗ[K] Y)
    change Surjective (L : X →ₗ[K] Y) ↔ ↑(finrank K Y) ≤ Module.rank K V
    rw [← Module.finrank_eq_rank]
    constructor
    · intro h
      have hv : V = ⊤ := LinearMap.range_eq_top.mpr h
      rw [hv, finrank_top]
    · intro h
      have hi : finrank K Y ≤ finrank K V := by exact_mod_cast h
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
        (le_antisymm V.finrank_le hi))
  rw [he]
  exact isOpen_setOfPred_nat_le_rank _

lemma Jet.persist [FiniteDimensional K P] [FiniteDimensional K X] [FiniteDimensional K Y]
    (hf : Jet K F d) (q : P × X) (hs : Surjective (d q))
    {good : P × X → Prop} (hg : ∀ᶠ x in 𝓝 q, good x)
    (s : Set P) (hd : Dense s) :
    ∃ x, x.1 ∈ s ∧ good x ∧ F x = F q ∧ Surjective (d x) := by
  let H (x : P × X) := (x.1, F x)
  have ha : AnalyticAt K H q := analyticAt_fst.prod (hf q).1
  have form (x : P × X) (v : P × X) :
      fderiv K H x v = (v.1, fderiv K F x v) := by
    unfold H
    rw [analyticAt_fst.differentiableAt.fderiv_prodMk (hf x).1.differentiableAt, fderiv_fst]
    rfl
  have onto : Surjective (fderiv K H q) := by
    rintro ⟨a,b⟩
    obtain ⟨h, hh⟩ := hs (b - fderiv K F q (a,0))
    refine ⟨(a,0) + (0,h), ?_⟩
    rw [map_add, form, form, (hf q).2, hh]
    simp
  have : CompleteSpace (P × X) := FiniteDimensional.complete K _
  have : CompleteSpace (P × Y) := FiniteDimensional.complete K _
  have hr : ∀ᶠ x in 𝓝 q, Surjective (fderiv K H x) :=
    ha.fderiv.continuousAt.preimage_mem_nhds (surjOpen.mem_nhds onto)
  have hn : H '' {x | good x ∧ Surjective (fderiv K H x)} ∈ 𝓝 (H q) := by
    rw [← ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)]
    exact image_mem_map (hg.and hr)
  have hm : (fun a => (a,F q)) ⁻¹' (H '' {x | good x ∧ Surjective (fderiv K H x)}) ∈
      𝓝 q.1 := (Continuous.prodMk_left (F q)).continuousAt.preimage_mem_nhds hn
  obtain ⟨a, ⟨x, ⟨hx, hsur⟩, he⟩, has⟩ := mem_closure_iff_nhds.mp (hd q.1) _ hm
  have h₁ : x.1 = a := congrArg Prod.fst he
  refine ⟨x, h₁.symm ▸ has, hx, congrArg Prod.snd he, ?_⟩
  intro b
  obtain ⟨⟨u,v⟩, huv⟩ := hsur (0,b)
  rw [form] at huv
  have hu : u = 0 := congrArg Prod.fst huv
  subst u
  exact ⟨v, ((hf x).2 v).symm.trans (congrArg Prod.snd huv)⟩

end

section

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

local instance normGroup (B : Arena K) : NormedAddCommGroup B.A :=
  NormedAddCommGroup.induced _ _ (Module.finBasis K B.A).equivFun
    (Module.finBasis K B.A).equivFun.injective

local instance normSpace (B : Arena K) : NormedSpace K B.A :=
  NormedSpace.induced _ _ _ (Module.finBasis K B.A).equivFun

section
variable {B : Arena K} {P X : Type} [NormedAddCommGroup P] [NormedSpace K P]
  [NormedAddCommGroup X] [NormedSpace K X]

def arenaMul (B : Arena K) : B.A →L[K] B.A →L[K] B.A :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul K B.A))

lemma Jet.mul {F G : P × X → B.A} {d e : P × X → X → B.A}
    (hf : Jet K F d) (hg : Jet K G e) :
    Jet K (fun q => F q * G q) (fun q h => d q h * G q + F q * e q h) :=
  Jet.bilin (arenaMul B) hf hg

lemma Jet.sub {F G : P × X → B.A} {d e : P × X → X → B.A}
    (hf : Jet K F d) (hg : Jet K G e) :
    Jet K (fun q => F q - G q) (fun q h => d q h - e q h) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Jet.param (L : P →L[K] B.A) :
    Jet K (fun q : P × X => L q.1) (fun _ _ => 0) := by
  have h : Jet K (fun q : P × X => L q.1) (fun _ _ => L 0) :=
    Jet.linear (L.comp (ContinuousLinearMap.fst K P X))
  simpa only [map_zero] using h

lemma wordJet (t : K) (y : P → B.A × B.A) (z : X →L[K] B.A)
    (hy : Jet K (fun q : P × X => (y q.1).1) (fun _ _ => 0))
    (hy' : Jet K (fun q : P × X => (y q.1).2) (fun _ _ => 0)) (f : Word) :
    Jet K (fun q : P × X => Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹)
      (y q.1) (z q.2) f)
      (fun q h => Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹)
        (y q.1) (z q.2) (z h) f) := by
  induction f with
  | left => exact hy
  | right => exact hy'
  | last => exact Jet.linear (z.comp (ContinuousLinearMap.snd K P X))
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => exact ih.mul jh
  | _ => exact Jet.const _

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace K E]

abbrev Args (P : Type) (B : Arena K) (I : Type) := P × B.A × (I → B.A)

def sys (s : I → B.A) (F : Args P B I → I → B.A)
    (L : B.A →ₗ[K] E) (x : Args P B I) : (I → B.A) × E :=
  (fun i => F x i * x.2.2 i - x.2.2 i * s i, L x.2.1)

def dsys (s : I → B.A) (F : Args P B I → I → B.A)
    (d : Args P B I → B.A → I → B.A)
    (L : B.A →ₗ[K] E) (x : Args P B I) (v : B.A × (I → B.A)) : (I → B.A) × E :=
  (fun i => d x v.1 i * x.2.2 i + F x i * v.2 i - v.2 i * s i, L v.1)

lemma systemJet (s : I → B.A) (F : Args P B I → I → B.A)
    (d : Args P B I → B.A → I → B.A) (L : B.A →ₗ[K] E)
    (hf : ∀ i, Jet K (fun x => F x i) (fun x v => d x v.1 i)) :
    Jet K (sys s F L) (dsys s F d L) := by
  let V := B.A × (I → B.A)
  have hu (i : I) : Jet K (fun x : Args P B I => x.2.2 i) (fun _ v => v.2 i) :=
    Jet.linear ((ContinuousLinearMap.proj i : (I → B.A) →L[K] B.A).comp
      ((ContinuousLinearMap.snd K B.A (I → B.A)).comp (ContinuousLinearMap.snd K P V)))
  have hl : Jet K (fun x : Args P B I => L x.2.1) (fun _ v => L v.1) :=
    Jet.linear ((LinearMap.toContinuousLinearMap L).comp
      ((ContinuousLinearMap.fst K B.A (I → B.A)).comp (ContinuousLinearMap.snd K P V)))
  unfold sys dsys
  refine Jet.prod (Jet.pi fun i => ?_) hl
  simpa only [mul_zero, add_zero] using ((hf i).mul (hu i)).sub ((hu i).mul (Jet.const (s i)))

lemma solveSystem [FiniteDimensional K P] [FiniteDimensional K E]
    (s : I → B.A) (F : Args P B I → I → B.A)
    (d : Args P B I → B.A → I → B.A) (L : B.A →ₗ[K] E)
    (hf : ∀ i, Jet K (fun x => F x i) (fun x v => d x v.1 i))
    (q : Args P B I) (hu : ∀ i, q.2.2 i ≠ 0)
    (hs : ∀ i, F q i * q.2.2 i = q.2.2 i * s i)
    (hr : Surjective (dsys s F d L q))
    (good : Args P B I → Prop) (hg : ∀ᶠ x in 𝓝 q, good x)
    (T : Set P) (hd : Dense T) :
    ∃ x : Args P B I, x.1 ∈ T ∧ good x ∧ (∀ i, x.2.2 i ≠ 0) ∧
      (∀ i, F x i * x.2.2 i = x.2.2 i * s i) ∧ Surjective (dsys s F d L x) := by
  have hn : ∀ᶠ x in 𝓝 q, ∀ i, x.2.2 i ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun x : Args P B I => x.2.2 i) q by fun_prop).eventually_ne (hu i)
  obtain ⟨x, hx, ⟨hg', hu'⟩, he, hr'⟩ := (systemJet s F d L hf).persist q hr (hg.and hn) T hd
  refine ⟨x, hx, hg', hu', ?_, hr'⟩
  intro i
  have h := congrFun (congrArg Prod.fst he) i
  change F x i * x.2.2 i - x.2.2 i * s i = F q i * q.2.2 i - q.2.2 i * s i at h
  simpa only [hs i, sub_self, sub_eq_zero] using h

end

section

open Polynomial
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  {B : Arena K}

lemma linePoly (y w : B.A × B.A) (hw : Generates B w) (a : B.A) :
    ∃ p : Polynomial B.A, p.eval (algebraMap K B.A 1) = a ∧
      ∀ c : K, p.eval (algebraMap K B.A c) ∈ Algebra.adjoin K
        ({y.1 + c • (w.1-y.1), y.2 + c • (w.2-y.2)} : Set B.A) := by
  have ha : a ∈ Algebra.adjoin K ({w.1,w.2} : Set B.A) := by
    rw [show Algebra.adjoin K ({w.1,w.2} : Set B.A) = ⊤ from hw]
    exact Algebra.mem_top
  have gen (v u : B.A) (c : K) :
      (C v + X * C (u-v)).eval (algebraMap K B.A c) = v + c • (u-v) := by
    rw [eval_add, eval_mul_C_of_commute (Algebra.commutes c _).symm, eval_C, eval_X, Algebra.smul_def]
  have hm (p q : Polynomial B.A) (c : K) :
      (p*q).eval (algebraMap K B.A c) = p.eval (algebraMap K B.A c) * q.eval (algebraMap K B.A c) :=
    eval₂_mul_noncomm (RingHom.id _) _ (fun i => (Algebra.commutes c _).symm)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · refine ⟨C y.1 + X * C (w.1-y.1), ?_, fun c => ?_⟩
      · rw [gen, one_smul]; abel
      · rw [gen]; exact Algebra.subset_adjoin (by simp)
    · obtain rfl : x = w.2 := hx
      refine ⟨C y.2 + X * C (w.2-y.2), ?_, fun c => ?_⟩
      · rw [gen, one_smul]; abel
      · rw [gen]; exact Algebra.subset_adjoin (by simp)
  | algebraMap r =>
    exact ⟨C (algebraMap K B.A r), eval_C, fun c => by rw [eval_C]; exact Subalgebra.algebraMap_mem _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp, hp'⟩ := hx
    obtain ⟨q, hq, hq'⟩ := hy
    refine ⟨p+q, by rw [eval_add, hp, hq], fun c => ?_⟩
    rw [eval_add]
    exact Subalgebra.add_mem _ (hp' c) (hq' c)
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp, hp'⟩ := hx
    obtain ⟨q, hq, hq'⟩ := hy
    refine ⟨p*q, by rw [hm, hp, hq], fun c => ?_⟩
    rw [hm]
    exact Subalgebra.mul_mem _ (hp' c) (hq' c)

lemma coordPoly (p : Polynomial B.A) (l : B.A →ₗ[K] K) :
    ∃ q : Polynomial K, ∀ c : K, q.eval c = l (p.eval (algebraMap K B.A c)) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C (l (p.coeff i)) * X ^ i, fun c => ?_⟩
  rw [eval_finsetSum, eval_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_C_mul, eval_X_pow, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

lemma densePair (hf : Full B) : Dense {y | Generates B y} := by
  classical
  intro y
  obtain ⟨w, hw⟩ := hf.1
  let b := Module.finBasis K B.A
  choose p hp hmem using fun i => linePoly y w hw (b i)
  choose q hq using fun i j => coordPoly (B := B) (p j) (b.coord i)
  let M : Matrix (Fin (finrank K B.A)) (Fin (finrank K B.A)) (Polynomial K) := Matrix.of q
  let v (c : K) := fun j => (p j).eval (algebraMap K B.A c)
  have hd (c : K) : M.det.eval c = b.det (v c) := by
    change evalRingHom c M.det = _
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    exact hq i j c
  have hn : M.det.eval 1 = 1 := by
    rw [hd, show v 1 = b from funext hp, Module.Basis.det_self]
  let line (c : K) := (y.1 + c • (w.1-y.1), y.2 + c • (w.2-y.2))
  have hcont : Continuous line := by unfold line; fun_prop
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hV : line ⁻¹' U ∈ 𝓝 (0 : K) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa [line] using hU)
  have hex : ∃ c ∈ line ⁻¹' U, M.det.eval c ≠ 0 := by
    by_contra! h
    have hz : M.det = 0 := Polynomial.eq_of_infinite_eval_eq _ _
      ((infinite_of_mem_nhds _ hV).mono (fun x hx => by simp [h x hx]))
    simp [hz] at hn
  obtain ⟨c, hc, hdet⟩ := hex
  refine ⟨line c, hc, ?_⟩
  rw [hd] at hdet
  have hsp := (b.is_basis_iff_det (v := v c)).mpr (isUnit_iff_ne_zero.mpr hdet)
  change Algebra.adjoin K ({(line c).1, (line c).2} : Set B.A) = ⊤
  apply Algebra.toSubmodule_eq_top.mp
  apply top_unique
  rw [← hsp.2]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hmem i c

end

section

variable {S : Spec} {t : K} {B : Arena K}

lemma varyPair {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (hf : Full B) (p : Point S B) (L : B.A →ₗ[K] E)
    (hs : Solves t p) (hr : Regular t p L) (f : Word) (hne : p.val t f ≠ 0) :
    ∃ q : Point S B, Solves t q ∧ Regular t q L ∧ q.val t f ≠ 0 ∧ Generates B q.y := by
  let e := (Module.finBasis K E).equivFun
  letI := NormedAddCommGroup.induced _ _ e e.injective
  letI := NormedSpace.induced K E _ e
  let P := B.A × B.A
  let X := B.A × (S.I → B.A)
  let pt (x : P × X) : Point S B := ⟨x.1, x.2.1, p.s, x.2.2⟩
  let F (x : P × X) (i : S.I) := (pt x).val t (S.w i)
  let d (x : P × X) (h : B.A) (i : S.I) := (pt x).dv t h (S.w i)
  let q : P × X := (p.y, p.z, p.u)
  have hj (w : Word) : Jet K (fun x => (pt x).val t w) (fun x v => (pt x).dv t v.1 w) :=
    wordJet (B := B) t (fun y : P => y) (ContinuousLinearMap.fst K B.A (S.I → B.A))
      (Jet.param (ContinuousLinearMap.fst K B.A B.A))
      (Jet.param (ContinuousLinearMap.snd K B.A B.A)) w
  have hsur : Surjective (dsys p.s F d L q) := by
    rintro ⟨b,a⟩
    obtain ⟨h, v, hb, he⟩ := hr b a
    exact ⟨(h,v), Prod.ext hb he⟩
  have hgood : ∀ᶠ x in 𝓝 q, (pt x).val t f ≠ 0 :=
    (hj f q).1.continuousAt.eventually_ne hne
  obtain ⟨x,hx,hn,hu,he,hr'⟩ := solveSystem p.s F d L (fun i => hj (S.w i)) q
    (fun i => (hs i).2.1) (fun i => (hs i).2.2) hsur _ hgood _ (densePair hf)
  refine ⟨pt x, fun i => ⟨(hs i).1, hu i, he i⟩, ?_, hn, hx⟩
  intro b a
  obtain ⟨⟨h,v⟩, hv⟩ := hr' (b,a)
  exact ⟨h, v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

end

section

variable {B : Arena K} {S : Spec} {t : K}

def DenseScalars (t : K) : Prop :=
  Dense (Subring.closure ({t, t⁻¹} : Set K) : Set K)

def Scalars (B : Arena K) (t : K) (y : B.A × B.A) : Subring B.A where
  carrier := {a | ∃ f : Word, ∀ z h : B.A,
    Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z f = a ∧
    Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z h f = 0}
  zero_mem' := ⟨.zero, fun _ _ => ⟨rfl, rfl⟩⟩
  one_mem' := ⟨.one, fun _ _ => ⟨rfl, rfl⟩⟩
  neg_mem' := by
    rintro x ⟨f,hf⟩
    exact ⟨.neg f, fun z h => by simp only [Word.ev, Word.diff, (hf z h).1, (hf z h).2, neg_zero, and_self]⟩
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨.add f g, fun z h => ?_⟩
    simp only [Word.ev, Word.diff, (hf z h).1, (hf z h).2, (hg z h).1, (hg z h).2, add_zero, and_self]
  mul_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨.mul f g, fun z h => ?_⟩
    simp only [Word.ev, Word.diff, (hf z h).1, (hf z h).2, (hg z h).1, (hg z h).2,
      mul_zero, zero_mul, add_zero, and_self]

lemma scalarDense (hd : DenseScalars t) (y : B.A × B.A) (hy : Generates B y) :
    Dense (Scalars B t y : Set B.A) := by
  let R := Scalars B t y
  have h : Subring.closure ({t,t⁻¹} : Set K) ≤ R.comap (algebraMap K B.A) := by
    apply Subring.closure_le.mpr
    intro c hc
    rcases hc with rfl | hc
    · exact ⟨.par, fun _ _ => ⟨rfl,rfl⟩⟩
    · obtain rfl : c = t⁻¹ := hc
      exact ⟨.rev, fun _ _ => ⟨rfl,rfl⟩⟩
  have cm : Continuous (Function.uncurry (fun a b : B.A => a * b)) :=
    continuous_iff_continuousAt.mpr (fun x => ((arenaMul B).analyticAt_bilinear x).continuousAt)
  intro a
  have ha : a ∈ Algebra.adjoin K ({y.1,y.2} : Set B.A) := by
    rw [show Algebra.adjoin K ({y.1,y.2} : Set B.A) = ⊤ from hy]
    exact Algebra.mem_top
  change a ∈ closure (R : Set B.A)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    apply subset_closure
    rcases hx with rfl | hx
    · exact ⟨.left, fun _ _ => ⟨rfl,rfl⟩⟩
    · obtain rfl : x = y.2 := hx
      exact ⟨.right, fun _ _ => ⟨rfl,rfl⟩⟩
  | algebraMap r => exact map_mem_closure (continuous_algebraMap K B.A) (hd r) (fun _ hc => h hc)
  | add _ _ _ _ hx hy =>
    exact map_mem_closure₂ (f := fun a b : B.A => a + b) (by unfold uncurry; fun_prop)
      hx hy (fun _ ha _ hb => R.add_mem ha hb)
  | mul _ _ _ _ hx hy => exact map_mem_closure₂ cm hx hy (fun _ ha _ hb => R.mul_mem ha hb)

abbrev Coefs (B : Arena K) (m : ℕ) := B.A × (Fin m → B.A) × (Fin m → B.A)

variable {m : ℕ}

def linPart (c : Coefs B m) (z : B.A) : B.A := ∑ i, c.2.1 i * z * c.2.2 i

def aff (c : Coefs B m) (z : B.A) : B.A := c.1 + linPart c z

def allowed (B : Arena K) (t : K) (y : B.A × B.A) (m : ℕ) : Set (Coefs B m) :=
  let R : Set B.A := Scalars B t y
  let W := Set.pi (Set.univ : Set (Fin m)) (fun _ => R)
  R ×ˢ W ×ˢ W

lemma allowedDense (hd : DenseScalars t) (y : B.A × B.A) (hy : Generates B y) (m : ℕ) :
    Dense (allowed B t y m) := by
  have h := scalarDense hd y hy
  have hw := dense_pi (s := fun _ : Fin m => (Scalars B t y : Set B.A)) Set.univ (fun _ _ => h)
  exact h.prod (hw.prod hw)

lemma allowedWord (y : B.A × B.A) (c : Coefs B m) (hc : c ∈ allowed B t y m) :
    ∃ g : Word, ∀ z h : B.A,
      Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z g = aff c z ∧
      Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z h g = linPart c h := by
  obtain ⟨f, hf⟩ := hc.1
  have h (s : Finset (Fin m)) : ∃ g : Word, ∀ z h : B.A,
      Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z g =
        c.1 + ∑ i ∈ s, c.2.1 i * z * c.2.2 i ∧
      Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹) y z h g =
        ∑ i ∈ s, c.2.1 i * h * c.2.2 i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, fun z h => by simpa using hf z h⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨a,ha⟩ := hc.2.1 i (Set.mem_univ _)
      obtain ⟨b,hb⟩ := hc.2.2 i (Set.mem_univ _)
      refine ⟨.add (.mul (.mul a .last) b) g, fun z h => ?_⟩
      simp only [Word.ev, Word.diff, (hg z h).1, (hg z h).2, (ha z h).1, (ha z h).2,
        (hb z h).1, (hb z h).2, zero_mul, mul_zero, zero_add, add_zero, Finset.sum_insert hi]
      exact ⟨by abel,True.intro⟩
  exact h Finset.univ

lemma affJet {I : Type} [Fintype I] :
    Jet K (fun q : Args (Coefs B m) B I => aff q.1 q.2.1)
      (fun q h => linPart q.1 h.1) := by
  let V := B.A × (I → B.A)
  let W := Fin m → B.A
  let P := Coefs B m
  let l : P →L[K] W := (ContinuousLinearMap.fst K W W).comp (ContinuousLinearMap.snd K B.A (W × W))
  let r : P →L[K] W := (ContinuousLinearMap.snd K W W).comp (ContinuousLinearMap.snd K B.A (W × W))
  have hz : Jet K (fun q : P × V => q.2.1) (fun _ h => h.1) :=
    Jet.linear ((ContinuousLinearMap.fst K B.A (I → B.A)).comp (ContinuousLinearMap.snd K P V))
  have hh (s : Finset (Fin m)) :
      Jet K (fun q : P × V => ∑ i ∈ s, q.1.2.1 i * q.2.1 * q.1.2.2 i)
        (fun q h => ∑ i ∈ s, q.1.2.1 i * h.1 * q.1.2.2 i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Jet.const _
    | @insert i s hi ih =>
      let pr : W →L[K] B.A := ContinuousLinearMap.proj i
      have h₁ : Jet K (fun q : P × V => q.1.2.1 i) (fun _ _ => 0) := Jet.param (pr.comp l)
      have h₂ : Jet K (fun q : P × V => q.1.2.2 i) (fun _ _ => 0) := Jet.param (pr.comp r)
      simpa only [Finset.sum_insert hi, zero_mul, zero_add, mul_zero, add_zero]
        using (((h₁.mul hz).mul h₂).add ih)
  have hc : Jet K (fun q : P × V => q.1.1) (fun _ _ => 0) :=
    Jet.param (ContinuousLinearMap.fst K B.A (W × W))
  simpa only [aff, linPart, zero_add] using! hc.add (hh Finset.univ)

def diffLin (p : Point S B) (t : K) : Word → B.A →ₗ[K] B.A
  | .last => LinearMap.id
  | .add a b => diffLin p t a + diffLin p t b
  | .neg a => -diffLin p t a
  | .mul a b => (LinearMap.mulRight K (p.val t b)).comp (diffLin p t a) +
      (LinearMap.mulLeft K (p.val t a)).comp (diffLin p t b)
  | _ => 0

lemma diffLin_apply (p : Point S B) (t : K) (w : Word) (h : B.A) :
    diffLin p t w h = p.dv t h w := by
  induction w with
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | neg a ha => exact congrArg Neg.neg ha
  | mul a b ha hb =>
    exact congrArg₂ (· + ·) (congrArg (· * p.val t b) ha) (congrArg (p.val t a * ·) hb)
  | _ => rfl

set_option maxHeartbeats 800000 in
lemma prescribe (hf : Full B) (p : Point S B) (f : Word) (hne : p.val t f ≠ 0)
    (s : B.A) (N : B.A →ₗ[K] B.A) :
    ∃ (m : ℕ) (c : Coefs B m), p.val t f * aff c p.z = s ∧
      ∀ h, p.dv t h f * aff c p.z + p.val t f * linPart c h = N h := by
  let a := (p.val t f)⁻¹ * s
  let D : B.A →ₗ[K] B.A := (LinearMap.mulLeft K (p.val t f)⁻¹).comp
    (N - (LinearMap.mulRight K a).comp (diffLin p t f))
  obtain ⟨m,b,c,he⟩ := hf.2 D
  let v : Coefs B m := (a - D p.z,b,c)
  have hlin (h : B.A) : linPart v h = D h := (he h).symm
  have ha : aff v p.z = a := by
    unfold aff
    rw [hlin]
    change a - D p.z + D p.z = _
    abel
  refine ⟨m,v,by rw [ha]; exact mul_inv_cancel_left₀ hne s,fun h => ?_⟩
  rw [ha, hlin]
  change _ + p.val t f * ((p.val t f)⁻¹ * (N h - diffLin p t f h * a)) = _
  rw [diffLin_apply, mul_inv_cancel_left₀ hne]
  abel

variable {A : Arena K}

def insVal (t : K) (p : Point S B) (f : Word)
    (x : Args (Coefs B m) B (Option S.I)) : Option S.I → B.A :=
  let e := Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) p.y x.2.1
  fun i => i.elim (e f * aff x.1 x.2.1) (fun j => e (S.w j))

def insDiff (t : K) (p : Point S B) (f : Word)
    (x : Args (Coefs B m) B (Option S.I)) (h : B.A) : Option S.I → B.A :=
  let e := Word.ev (algebraMap K B.A t) (algebraMap K B.A t⁻¹) p.y x.2.1
  let d := Word.diff (algebraMap K B.A t) (algebraMap K B.A t⁻¹) p.y x.2.1 h
  fun i => i.elim (d f * aff x.1 x.2.1 + e f * linPart x.1 h) (fun j => d (S.w j))

lemma insJet (t : K) (p : Point S B) (f : Word) (i : Option S.I) :
    Jet K (fun x => insVal (m := m) t p f x i) (fun x v => insDiff t p f x v.1 i) := by
  have hw := wordJet (B := B) t (fun _ : Coefs B m => p.y)
    (ContinuousLinearMap.fst K B.A (Option S.I → B.A)) (Jet.const _) (Jet.const _)
  cases i with
  | none => exact (hw f).mul affJet
  | some j => exact hw (S.w j)

set_option maxHeartbeats 1200000 in
lemma insertRule (hd : DenseScalars t) (hf : Full B) (G : Growth t A B)
    (p : Point S B) (L : B.A →ₗ[K] (G.J → K)) (hs : Solves t p) (hr : Regular t p L)
    (f : Word) (hne : p.val t f ≠ 0) (hy : Generates B p.y)
    (P : (G.J → K) →ₗ[K] B.A) (r : (G.J → K) →ₗ[K] K)
    (hc : ∀ (b : B.A) (e : K), ∃ a v, P a + commMap B G.s v = b ∧ r a = e) :
    ∃ (g : Word) (q : Point (S.push (.mul f g) G.n) B), Live t q := by
  obtain ⟨m,c,hv,hdv⟩ := prescribe hf p f hne G.s (P.comp L)
  let I := Option S.I
  let s (i : Option S.I) := i.elim G.s p.s
  let u (i : Option S.I) := i.elim 1 p.u
  let F := insVal (m := m) t p f
  let d := insDiff (m := m) t p f
  let l := r.comp L
  let q : Args (Coefs B m) B I := (c, p.z, u)
  have hu (i : I) : q.2.2 i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some j => exact (hs j).2.1
  have hq (i : I) : F q i * q.2.2 i = q.2.2 i * s i := by
    cases i with
    | none =>
      change p.val t f * aff c p.z * 1 = 1 * G.s
      rw [hv, mul_one, one_mul]
    | some j => exact (hs j).2.2
  have hsur : Surjective (dsys s F d l q) := by
    rintro ⟨b,e⟩
    obtain ⟨a,v,hb,he⟩ := hc (b none) e
    obtain ⟨h,v',hh,ha⟩ := hr (fun i => b (some i)) a
    refine ⟨(h,fun i : Option S.I => i.elim v v'), Prod.ext ?_ ?_⟩
    · funext i
      cases i with
      | some j => exact congrFun hh j
      | none =>
        change (p.dv t h f * aff c p.z + p.val t f * linPart c h) * 1 +
          p.val t f * aff c p.z * v - v * G.s = b none
        rw [hdv, hv, mul_one, LinearMap.comp_apply, ha]
        change P a + (G.s * v - v * G.s) = _ at hb
        rw [← hb]
        abel
    · change r (L h) = _
      rw [ha, he]
  obtain ⟨x,hx,_,hu',he,hr'⟩ := solveSystem s F d l (insJet t p f) q hu hq hsur
    (fun _ => True) (by simp) _ (allowedDense hd p.y hy m)
  obtain ⟨g,hg⟩ := allowedWord p.y x.1 hx
  let q' : Point (S.push (.mul f g) G.n) B := ⟨p.y, x.2.1, s, x.2.2⟩
  have hval (i : Option S.I) : q'.val t ((S.push (.mul f g) G.n).w i) = F x i := by
    cases i with
    | some j => rfl
    | none => exact congrArg (q'.val t f * ·) (hg x.2.1 0).1
  have hdiff (h : B.A) (i : Option S.I) : q'.dv t h ((S.push (.mul f g) G.n).w i) = d x h i := by
    cases i with
    | some j => rfl
    | none =>
      exact congrArg₂ (· + ·) (congrArg (q'.dv t h f * ·) (hg x.2.1 h).1)
        (congrArg (q'.val t f * ·) (hg x.2.1 h).2)
  refine ⟨g, q', ?_, l, ?_⟩
  · intro i
    refine ⟨?_, hu' i, ?_⟩
    · cases i with
      | none => exact G.eqn
      | some j => exact (hs j).1
    · exact (congrArg (fun a => a * x.2.2 i) (hval i)).trans (he i)
  · intro b e
    obtain ⟨⟨h,v⟩,hh⟩ := hr' (b,e)
    refine ⟨h, v, ?_, congrArg Prod.snd hh⟩
    funext i
    exact (congrArg₂ (fun a b => a * x.2.2 i + b * v i - v i * s i)
      (hdiff h i) (hval i)).trans (congrFun (congrArg Prod.fst hh) i)

end

end
section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {t : K} {S : Spec}
lemma extend (D : Supply K t) (hd : DenseScalars t) (ht : t ≠ 0)
    (hS : Feasible D S) (f : Word) :
    ∃ S', Feasible D S' ∧ Stronger D S' S ∧
      (Holds D S' (fun _ ev => ev f = 0) ∨
        ∃ w, Holds D S' (fun _ ev => ev f * ev w = 1)) := by
  by_cases hz : Holds D S (fun _ ev => ev f = 0)
  · exact ⟨S, hS, fun _ h => h, .inl hz⟩
  unfold Holds at hz
  push Not at hz
  obtain ⟨A, hA, p, hp, hne⟩ := hz
  obtain ⟨B, hB, ⟨G⟩⟩ := D.grow A hA
  obtain ⟨q, L, hs, hr, he⟩ := amplify G p hp
  have hn : q.val t f ≠ 0 := by
    rw [he]
    intro heq
    exact hne (G.emb.injective (heq.trans (map_zero G.emb).symm))
  obtain ⟨q', hs', hr', hn', hy⟩ := varyPair (D.full B hB) q L hs hr f hn
  obtain ⟨P, r, hc⟩ := splitOutputs G
  obtain ⟨g, q'', hq⟩ := insertRule hd (D.full B hB) G q' L hs' hr' f hn' hy P r hc
  exact ⟨_, ⟨B, hB, q'', hq⟩, forget D S _ _, .inr (forceRightInv D ht S f g G.n G.pos)⟩

end
section

variable {K : Type} [Field K] {R : Type} [DivisionRing R] [Algebra K R]

def Elem (f : R →ₗ[K] R) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → R), ∀ h, f h = ∑ i, a i * h * b i

variable {f g : R →ₗ[K] R}

lemma Elem.add (hf : Elem f) (hg : Elem g) : Elem (f + g) := by
  obtain ⟨m,a,b,h⟩ := hf
  obtain ⟨n,c,d,k⟩ := hg
  refine ⟨m+n, Fin.append a c, Fin.append b d, fun x => ?_⟩
  rw [LinearMap.add_apply, h, k, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma Elem.left (hf : Elem f) (u : R) : Elem ((LinearMap.mulLeft K u).comp f) := by
  obtain ⟨m,a,b,h⟩ := hf
  refine ⟨m, fun i => u * a i, b, fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h, Finset.mul_sum, mul_assoc]

lemma Elem.right (hf : Elem f) (u : R) : Elem ((LinearMap.mulRight K u).comp f) := by
  obtain ⟨m,a,b,h⟩ := hf
  refine ⟨m, a, fun i => b i * u, fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, h, Finset.sum_mul, mul_assoc]

lemma Elem.sub (hf : Elem f) (hg : Elem g) : Elem (f - g) := by
  have he : f - g = f + (LinearMap.mulLeft K (-1 : R)).comp g := by
    ext x
    simp [sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.left _)

lemma elemId : Elem (LinearMap.id : R →ₗ[K] R) :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp⟩

def Kills (s : Finset R) (f : R →ₗ[K] R) : Prop := ∀ x ∈ s, f x = 0

lemma elemSeparation (hc : ∀ z : R, (∀ u : R, u*z=z*u) → ∃ k : K, algebraMap K R k = z)
    (s : Finset R) (x : R) (hx : x ∉ Submodule.span K (s : Set R)) :
    ∃ f : R →ₗ[K] R, Elem f ∧ Kills s f ∧ f x = 1 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hn : x ≠ 0 := fun h => hx (h.symm ▸ Submodule.zero_mem _)
    exact ⟨_, elemId.left x⁻¹, fun y hy => by simp at hy, inv_mul_cancel₀ hn⟩
  | @insert y s hy ih =>
    have hx' : x ∉ Submodule.span K (s : Set R) :=
      fun h => hx (Submodule.span_mono (by intro a ha; exact Finset.mem_insert_of_mem ha) h)
    by_cases hys : y ∈ Submodule.span K (s : Set R)
    · obtain ⟨f,hf,hs,hx1⟩ := ih x hx'
      refine ⟨f,hf,?_,hx1⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact LinearMap.eqOn_span (f := f) (g := 0) (s := (s : Set R))
          (fun _ h => hs _ h) hys
      · exact hs _ ha
    obtain ⟨f,hf,hs,hfy⟩ := ih y hys
    have enough (g : R →ₗ[K] R) (hg : Elem g) (hz : Kills s g) (hy0 : g y = 0)
        (h : g x ≠ 0) : ∃ f : R →ₗ[K] R, Elem f ∧ Kills (insert y s) f ∧ f x = 1 := by
      refine ⟨_,hg.left (g x)⁻¹,?_,inv_mul_cancel₀ h⟩
      intro a ha
      change _ * g a = 0
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [hy0]
      · simp [hz a ha]
    by_cases c : ∀ u : R, u*f x = f x*u
    · obtain ⟨k,hk⟩ := hc (f x) c
      have hn : x - k • y ∉ Submodule.span K (s : Set R) := by
        intro h
        apply hx
        rw [Finset.coe_insert, Submodule.mem_span_insert]
        exact ⟨k, _, h, by abel⟩
      obtain ⟨g,hg,hgs,hgx⟩ := ih _ hn
      apply enough _ (hg.sub (hf.right (g y)))
      · intro a ha
        simp [hgs a ha, hs a ha]
      · simp [hfy]
      · rw [map_sub, map_smul, Algebra.smul_def, hk] at hgx
        change g x - f x * g y ≠ 0
        exact hgx.symm ▸ one_ne_zero
    · push Not at c
      obtain ⟨u,hu⟩ := c
      apply enough _ ((hf.left u).sub (hf.right u))
      · intro a ha
        simp [hs a ha]
      · simp [hfy]
      · exact fun h => hu (sub_eq_zero.mp h)

lemma elemInterpolate (hc : ∀ z : R, (∀ u : R, u*z=z*u) → ∃ k : K, algebraMap K R k = z)
    (s : Finset R) (L : R →ₗ[K] R) : ∃ f : R →ₗ[K] R, Elem f ∧ ∀ x ∈ s, f x = L x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,elemId,fun _ h => by simp at h⟩
  | @insert y s _ ih =>
    obtain ⟨f,hf,hs⟩ := ih
    by_cases h : y ∈ Submodule.span K (s : Set R)
    · refine ⟨f,hf,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact LinearMap.eqOn_span (f := f) (g := L) (s := (s : Set R)) (fun _ h => hs _ h) h
      exact hs _ hx
    obtain ⟨g,hg,hgs,hgy⟩ := elemSeparation hc s y h
    refine ⟨_,hf.add (hg.left (L y - f y)),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [hgy]
    · simp [hs x hx, hgs x hx]

lemma fullOfCenter (B : Arena K) (hg : ∃ y, Generates B y)
    (hc : ∀ z : B.A, (∀ u : B.A, u*z=z*u) → ∃ k : K, algebraMap K B.A k = z) : Full B := by
  classical
  refine ⟨hg,fun L => ?_⟩
  let b := Module.finBasis K B.A
  obtain ⟨f,hf,he⟩ := elemInterpolate hc (Finset.univ.image b) L
  have eq : f = L := b.ext fun i => he _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact eq ▸ hf

end

section

variable {K : Type} [Field K] {A B : Arena K} {J : Type} [Fintype J]

def combine (f : A.A →ₐ[K] B.A) (c : J → B.A) : (J → A.A) →ₗ[K] B.A where
  toFun x := ∑ j, f (x j) * c j
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [smul_mul_assoc, Finset.smul_sum]

lemma combine_inj (ha : Full A) (f : A.A →ₐ[K] B.A) (c : J → B.A)
    (hc : LinearIndependent K c) (hcom : ∀ j a, c j * f a = f a * c j) :
    Injective (combine f c) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change ∑ j, f (x j) * c j = 0 at hx
  funext j
  change x j = 0
  by_contra h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K h
  obtain ⟨m,a,b,he⟩ := ha.2 (l.smulRight (1 : A.A))
  apply hl
  refine Fintype.linearIndependent_iff.mp hc (fun i => l (x i)) ?_ j
  calc
    _ = ∑ i, f (l.smulRight (1 : A.A) (x i)) * c i := by
      simp only [LinearMap.smulRight_apply, map_smul, map_one, smul_mul_assoc, one_mul]
    _ = ∑ i, ∑ k : Fin m, f (a k) * (f (x i) * c i) * f (b k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, mul_assoc, hcom]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.sum_mul, ← Finset.mul_sum, hx, mul_zero, zero_mul]

lemma coords (ha : Full A) (f : A.A →ₐ[K] B.A) (c : J → B.A)
    (hc : LinearIndependent K c) (hcom : ∀ j a, c j * f a = f a * c j)
    (hd : Fintype.card J * finrank K A.A = finrank K B.A) :
    ∃ e : B.A ≃ₗ[K] (J → A.A), (∀ a b j, e (f a * b) j = a * e b j) ∧
      ∀ b a j, e (b * f a) j = e b j * a := by
  have he : finrank K (J → A.A) = finrank K B.A := by
    rw [finrank_pi_fintype]
    simpa using hd
  have hi := combine_inj ha f c hc hcom
  let e := LinearEquiv.ofBijective (combine f c)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  have hl (a : A.A) (x : J → A.A) : e (fun j => a * x j) = f a * e x := by
    change ∑ j, f (a * x j) * c j = f a * ∑ j, f (x j) * c j
    simp only [map_mul, Finset.mul_sum, mul_assoc]
  have hr (a : A.A) (x : J → A.A) : e (fun j => x j * a) = e x * f a := by
    change ∑ j, f (x j * a) * c j = (∑ j, f (x j) * c j) * f a
    simp only [map_mul, Finset.sum_mul, mul_assoc, hcom]
  refine ⟨e.symm, ?_, ?_⟩
  · intro a b j
    have eq : e.symm (f a * b) = fun i => a * e.symm b i :=
      e.symm_apply_eq.mpr (by rw [hl, e.apply_symm_apply])
    exact congrFun eq j
  · intro b a j
    have eq : e.symm (b * f a) = fun i => e.symm b i * a :=
      e.symm_apply_eq.mpr (by rw [hr, e.apply_symm_apply])
    exact congrFun eq j

end

section

open HahnSeries WithZero WithZeroMulInt MonoidWithZeroHom.ValueGroup₀
open scoped NNReal

abbrev Ftwo := ZMod 2
abbrev Series := LaurentSeries Ftwo

def unif : Series := single 1 1

lemma unif_ne : unif ≠ 0 := single_ne_zero one_ne_zero

lemma unif_pow (i : ℕ) : unif ^ i = single (i : ℤ) 1 := by
  simp [unif, single_pow]

lemma unif_inj : Injective (fun i : ℕ => unif ^ i) := by
  intro i j h
  change unif ^ i = unif ^ j at h
  rw [unif_pow, unif_pow] at h
  have e := congrArg (Valued.v (R := Series)) h
  rw [LaurentSeries.valuation_single_zpow, LaurentSeries.valuation_single_zpow,
    WithZero.exp_inj] at e
  omega

def seriesRank : (Valued.v (R := Series)).RankOne where
  hom' := (toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp embedding
  strictMono' := (toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).comp embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨unif, ?_⟩
    unfold unif
    rw [LaurentSeries.valuation_single_zpow]
    simp

def seriesNorm : NontriviallyNormedField Series := by
  letI := seriesRank
  exact Valued.toNontriviallyNormedField Series ℤᵐ⁰

lemma monoMem (i : ℤ) (c : Ftwo) :
    (single i c : Series) ∈ Subring.closure ({unif,unif⁻¹} : Set Series) := by
  have hc : c = 0 ∨ c = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) c
  let R := Subring.closure ({unif,unif⁻¹} : Set Series)
  rcases hc with rfl | rfl
  · rw [single_eq_zero]
    exact R.zero_mem
  cases i with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast, ← unif_pow]
    exact R.pow_mem (Subring.subset_closure (by simp)) i
  | negSucc i =>
    have hu : unif⁻¹ ∈ R := Subring.subset_closure (by simp)
    have h := R.pow_mem hu (i+1)
    rw [inv_pow, unif_pow, inv_single, inv_one] at h
    simpa [Int.negSucc_eq] using h

lemma seriesApprox (x : Series) (d : ℤ) :
    ∃ y ∈ Subring.closure ({unif,unif⁻¹} : Set Series), Valued.v (y-x) ≤ exp (-d) := by
  let u := Finset.Icc x.order d
  let y : Series := ∑ i ∈ u, single i (x.coeff i)
  refine ⟨y, Subring.sum_mem _ (fun i _ => monoMem i _), ?_⟩
  apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero Ftwo).mpr
  intro n hn
  rw [coeff_sub, sub_eq_zero]
  unfold y
  rw [coeff_sum]
  by_cases h : x.order ≤ n
  · rw [Finset.sum_eq_single_of_mem n (show n ∈ u from Finset.mem_Icc.mpr ⟨h,hn.le⟩)]
    · exact coeff_single_same _ _
    · exact fun i _ hi => coeff_single_of_ne (Ne.symm hi)
  · rw [coeff_eq_zero_of_lt_order (lt_of_not_ge h)]
    apply Finset.sum_eq_zero
    intro i hi
    apply coeff_single_of_ne
    exact ne_of_lt ((lt_of_not_ge h).trans_le (Finset.mem_Icc.mp hi).1)

lemma seriesDense : Dense (Subring.closure ({unif,unif⁻¹} : Set Series) : Set Series) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hu
  let b := embedding γ.val
  have hb : b ≠ 0 := fun he => γ.ne_zero (embedding_strictMono.injective
    (he.trans (map_zero _).symm))
  obtain ⟨y,hy,h⟩ := seriesApprox x (1 - log b)
  refine ⟨y,hγ ?_,hy⟩
  change Valued.v.restrict (y-x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  apply h.trans_lt
  change exp (-(1-log b)) < b
  exact (exp_lt_exp.mpr (show -(1-log b) < log b by omega)).trans_eq (exp_log hb)

end

namespace Cyclic

open HahnSeries

variable (E : Type) [Field E] [Algebra Ftwo E] [Finite E]

abbrev deg := finrank Ftwo E
abbrev Op := Module.End Ftwo E
abbrev Ambient := HahnSeries ℤ (Op E)

lemma deg_pos : 0 < deg E := Module.finrank_pos

def stretch : ℤ →+ ℤ where
  toFun i := deg E * i
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

lemma stretch_pos : 0 < (deg E : ℤ) := by exact_mod_cast deg_pos E

def dilation : ℤ ↪o ℤ where
  toFun := stretch E
  inj' := fun _ _ h => mul_left_cancel₀ (stretch_pos E).ne' h
  map_rel_iff' := mul_le_mul_iff_right₀ (stretch_pos E)

def coefMap : Series →+* Ambient E where
  toFun x := x.map (algebraMap Ftwo (Op E))
  map_zero' := HahnSeries.map_zero (algebraMap Ftwo (Op E) : ZeroHom Ftwo (Op E))
  map_one' := HahnSeries.map_one (algebraMap Ftwo (Op E)).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap Ftwo (Op E)).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap Ftwo (Op E) : Ftwo →ₙ+* Op E)

def scal : Series →+* Ambient E :=
  (embDomainRingHom (stretch E) (dilation E).injective
    (fun _ _ => mul_le_mul_iff_right₀ (stretch_pos E))).comp (coefMap E)

lemma scal_coeff (c : Series) (k : ℤ) :
    (scal E c).coeff (deg E * k) = algebraMap Ftwo (Op E) (c.coeff k) := by
  change (embDomain (dilation E) (coefMap E c)).coeff (dilation E k) = _
  rw [embDomain_coeff]
  rfl

lemma scal_other (c : Series) (k : ℤ) (hk : ¬(deg E : ℤ) ∣ k) :
    (scal E c).coeff k = 0 := by
  apply embDomain_of_notMem_range (f := dilation E)
  rintro ⟨j,hj⟩
  exact hk ⟨j,hj.symm⟩

lemma scal_comm (c : Series) (x : Ambient E) : scal E c * x = x * scal E c := by
  apply HahnSeries.ext; funext k
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_equiv (Equiv.prodComm ℤ ℤ)
  · rintro ⟨i,j⟩
    simp [Finset.mem_antidiagonal, add_comm, and_left_comm]
  · rintro ⟨i,j⟩ _
    change (scal E c).coeff i * x.coeff j = x.coeff j * (scal E c).coeff i
    by_cases h : (deg E : ℤ) ∣ i
    · obtain ⟨k,rfl⟩ := h
      rw [scal_coeff]
      exact Algebra.commutes _ _
    · rw [scal_other E c _ h, zero_mul, mul_zero]

local instance ambientAlg : Algebra Series (Ambient E) := (scal E).toAlgebra' (scal_comm E)

lemma scal_unif : scal E unif = single (deg E : ℤ) 1 := by
  change embDomain (dilation E) ((single (1 : ℤ) (1 : Ftwo)).map
    (algebraMap Ftwo (Op E) : ZeroHom Ftwo (Op E))) = _
  rw [HahnSeries.map_single, embDomain_single]
  change single ((deg E : ℤ) * 1) (algebraMap Ftwo (Op E) 1) = _
  rw [mul_one, map_one]

def twist := FiniteField.frobeniusAlgEquivOfAlgebraic Ftwo E

lemma twist_deg : twist E ^ deg E = 1 := by
  unfold twist deg
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, pow_orderOf_eq_one]

variable {E}

def op (i : ℕ) (a : E) : Op E :=
  (LinearMap.mulLeft Ftwo a).comp (twist E ^ i).toLinearMap

lemma op_apply (i : ℕ) (a b : E) : op i a b = a * (twist E ^ i) b := rfl

lemma op_mul (i j : ℕ) (a b : E) : op i a * op j b = op (i+j) (a * (twist E ^ i) b) := by
  ext x
  change op i a (op j b x) = _
  rw [op_apply, op_apply, op_apply, _root_.pow_add, AlgEquiv.mul_apply, map_mul, mul_assoc]

lemma op_one : op 0 (1 : E) = 1 := by
  ext x
  rw [op_apply, pow_zero, AlgEquiv.one_apply, one_mul]
  rfl

def v (i : ℕ) (a : E) : Ambient E := single (i : ℤ) (op i a)

lemma v_mul (i j : ℕ) (a b : E) : v i a * v j b = v (i+j) (a * (twist E ^ i) b) := by
  simp only [v, single_mul_single, op_mul, Nat.cast_add]

lemma v_one : v 0 (1 : E) = 1 := by
  rw [v, op_one, Nat.cast_zero]
  rfl

lemma v_pow (i j : ℕ) : v i (1 : E) ^ j = v (i*j) (1 : E) := by
  induction j with
  | zero => rw [pow_zero, mul_zero, v_one]
  | succ j ih => rw [pow_succ, ih, v_mul, map_one, one_mul, Nat.mul_succ]

lemma v_period (i : ℕ) (a : E) : v (deg E + i) a = unif • v i a := by
  change _ = scal E unif * v i a
  simp only [v, scal_unif, single_mul_single, Nat.cast_add, one_mul, op, _root_.pow_add,
    twist_deg, one_mul]

lemma v_deg : v (deg E) (1 : E) = algebraMap Series (Ambient E) unif := by
  simpa only [add_zero, v_one, Algebra.smul_def, mul_one] using v_period 0 (1 : E)

lemma v_coeff (c : Series) (i : ℕ) (a : E) (k : ℤ) :
    (c • v i a).coeff (↑i + ↑(deg E) * k) = algebraMap Ftwo (Op E) (c.coeff k) * op i a := by
  change (scal E c * single (i : ℤ) (op i a)).coeff _ = _
  rw [coeff_mul_single, add_sub_cancel_left, scal_coeff]

lemma v_other (c : Series) {i j : ℕ} (hi : i < deg E) (hj : j < deg E)
    (hne : i ≠ j) (a : E) (k : ℤ) : (c • v j a).coeff (↑i + ↑(deg E) * k) = 0 := by
  change (scal E c * single (j : ℤ) (op j a)).coeff _ = _
  rw [coeff_mul_single, scal_other, zero_mul]
  intro hd
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

set_option maxHeartbeats 1000000 in
lemma v_indep {I J : Type} [Fintype I] [Fintype J] (r : I → ℕ) (hr : Injective r)
    (hb : ∀ i, r i < deg E) (e : J → E) (he : LinearIndependent Ftwo e) :
    LinearIndependent Series (fun p : I × J => v (r p.1) (e p.2)) := by
  classical
  refine (Fintype.linearIndependent_iff (R := Series)
    (v := fun p : I × J => v (r p.1) (e p.2))).mpr ?_
  rintro g hg ⟨i,j⟩
  apply HahnSeries.ext; funext k
  rw [Fintype.sum_prod_type] at hg
  have h := congrArg (fun x : Ambient E => x.coeff (↑(r i) + ↑(deg E) * k) 1) hg
  simp only [coeff_sum, LinearMap.sum_apply, coeff_zero, LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · simp only [v_coeff, Module.End.mul_apply, Module.algebraMap_end_apply, op_apply, map_one,
      mul_one] at h
    exact Fintype.linearIndependent_iff.mp he (fun j => (g (i,j)).coeff k) h j
  · intro i' _ hne
    simp only [v_other _ (hb i) (hb i') (fun h => hne (hr h.symm)), LinearMap.zero_apply,
      Finset.sum_const_zero]

def liftBit (c : Ftwo) : Series := if c = 0 then 0 else 1

lemma bit (c : Ftwo) : c = 0 ∨ c = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) c

def vAdd (i : ℕ) : E →+ Ambient E where
  toFun := v i
  map_zero' := by
    have hz : op i (0 : E) = 0 := by ext x; simp [op_apply]
    rw [v, hz, single_eq_zero]
  map_add' a b := by
    have ha : op i (a+b) = op i a + op i b := by ext x; simp [op_apply, add_mul]
    rw [v, ha, single_add]
    rfl

variable (E)

abbrev Idx := Fin (deg E) × Fin (deg E)

def vec (p : Idx E) : Ambient E := v p.1 (finBasis Ftwo E p.2)

def space := Submodule.span Series (Set.range (vec E))

variable {E}

lemma expand {W : Type} [AddCommGroup W] [Module Series W] (f : E →+ W) (a : E) :
    (∑ j, liftBit ((finBasis Ftwo E).repr a j) • f (finBasis Ftwo E j)) = f a := by
  have h := congrArg f ((finBasis Ftwo E).sum_repr a)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rcases bit ((finBasis Ftwo E).repr a i) with h | h <;> simp [h, liftBit]

lemma v_mem (i : ℕ) (a : E) : v i a ∈ space E := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < deg E
    · change vAdd i a ∈ space E
      rw [← expand (W := Ambient E) (vAdd (E := E) i) a]
      exact (space E).sum_mem fun j _ => (space E).smul_mem _
        (Submodule.subset_span ⟨(⟨i,hi⟩,j),rfl⟩)
    · have := deg_pos E
      have h := (space E).smul_mem unif (ih (i - deg E) (by omega))
      rwa [← v_period, Nat.add_sub_of_le (by omega)] at h

lemma space_mul {x y : Ambient E} (hx : x ∈ space E) (hy : y ∈ space E) : x*y ∈ space E := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Series).mp hx
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Series).mp hy
  rw [Finset.sum_mul]
  apply (space E).sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply (space E).sum_mem
  intro j _
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, vec, vec, v_mul]
  exact (space E).smul_mem _ ((space E).smul_mem _ (v_mem _ _))

variable (E)

def ringSpace : Subalgebra Series (Ambient E) where
  carrier := space E
  add_mem' := (space E).add_mem
  mul_mem' := space_mul
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← v_one]
    exact (space E).smul_mem _ (v_mem _ _)

abbrev Obj := ↥(ringSpace E)

local instance objRing : Ring (Obj E) :=
  @Subalgebra.toRing Series (Ambient E) _ _ (ambientAlg E) (ringSpace E)

lemma vec_indep : LinearIndependent Series (vec E) :=
  v_indep (fun i : Fin (deg E) => i.val) Fin.val_injective (fun i => i.isLt)
    (finBasis Ftwo E) (finBasis Ftwo E).linearIndependent

def basis : Basis (Idx E) Series (Obj E) := Basis.span (vec_indep E)

local instance objFinite : FiniteDimensional Series (Obj E) := Module.Finite.of_basis (basis E)

lemma obj_dim : finrank Series (Obj E) = deg E * deg E := by
  rw [finrank_eq_card_basis (basis E)]
  simp [Idx]

variable {E}

def elem (i : ℕ) (a : E) : Obj E := ⟨v i a, v_mem i a⟩

lemma basis_elem (p : Idx E) : basis E p = elem p.1 (finBasis Ftwo E p.2) :=
  Subtype.ext (Basis.coe_span_apply (vec_indep E) p)

lemma elem_mul (i j : ℕ) (a b : E) :
    elem i a * elem j b = elem (i+j) (a * (twist E ^ i) b) :=
  Subtype.ext (v_mul i j a b)

lemma elem_one : elem 0 (1 : E) = 1 := Subtype.ext v_one

lemma elem_pow (i j : ℕ) : elem i (1 : E) ^ j = elem (i*j) (1 : E) := by
  apply Subtype.ext
  change (ringSpace E).val (_ ^ _) = _
  rw [map_pow]
  exact v_pow i j

lemma elem_period (i : ℕ) (a : E) : elem (deg E + i) a = unif • elem i a :=
  Subtype.ext (v_period i a)

lemma elem_deg : elem (deg E) (1 : E) = algebraMap Series (Obj E) unif := Subtype.ext v_deg

def elemAdd (i : ℕ) : E →+ Obj E where
  toFun := elem i
  map_zero' := Subtype.ext (map_zero (vAdd i))
  map_add' a b := Subtype.ext (map_add (vAdd i) a b)

lemma at_residue (x : Obj E) (i : Fin (deg E)) (k : ℤ) :
    ∃ a : E, x.val.coeff (↑i.val + ↑(deg E) * k) = op i a := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Series).mp
    (show x.val ∈ space E from x.property)
  rw [← hc, Fintype.sum_prod_type]
  simp only [coeff_sum, vec]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · refine ⟨∑ j, (c (i,j)).coeff k • finBasis Ftwo E j, ?_⟩
    ext y
    simp only [LinearMap.sum_apply, v_coeff, Module.End.mul_apply, Module.algebraMap_end_apply,
      op_apply, Finset.sum_mul, Algebra.smul_mul_assoc]
  · intro j _ hne
    simp only [v_other _ i.isLt j.isLt (fun h => hne (Fin.ext h.symm)), Finset.sum_const_zero]

lemma split_degree (E : Type) [Field E] [Algebra Ftwo E] [Finite E] (n : ℤ) :
    ∃ (i : Fin (deg E)) (k : ℤ), n = ↑i.val + ↑(deg E) * k := by
  have h := stretch_pos E
  have h₀ := Int.emod_nonneg n h.ne'
  have h₁ := Int.emod_lt_of_pos n h
  refine ⟨⟨(n % ↑(deg E)).toNat, by omega⟩, n / ↑(deg E), ?_⟩
  rw [Int.toNat_of_nonneg h₀, mul_comm]
  exact (Int.emod_add_ediv_mul n _).symm

lemma op_ne {i : ℕ} {a : E} : op i a ≠ 0 ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (by ext; simp [op_apply])
  · intro ha h
    have := DFunLike.congr_fun h 1
    simp [op_apply, ha] at this

lemma lead (x : Obj E) (hx : x ≠ 0) :
    ∃ (i : ℕ) (a : E), a ≠ 0 ∧ x.val.leadingCoeff = op i a := by
  have h : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨i,k,hk⟩ := split_degree E x.val.order
  obtain ⟨a,ha⟩ := at_residue x i k
  rw [← hk] at ha
  refine ⟨i,a,(op_ne (i := i.val)).mp ?_,?_⟩
  · rwa [← ha, Ne, coeff_order_eq_zero]
  · rw [leadingCoeff_of_ne_zero h, (WithTop.untop_eq_iff _).mpr (order_eq_orderTop_of_ne_zero h).symm]
    exact ha

local instance objNoZero (E : Type) [Field E] [Algebra Ftwo E] [Finite E] :
    NoZeroDivisors (Obj E) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    by_contra! hn
    obtain ⟨i,a,ha,hx⟩ := lead x hn.1
    obtain ⟨j,b,hb,hy⟩ := lead y hn.2
    have he : x.val * y.val = 0 := congrArg Subtype.val h
    have ht := coeff_mul_order_add_order x.val y.val
    rw [he, coeff_zero, hx, hy, op_mul] at ht
    exact (op_ne (i := i+j)).mpr (mul_ne_zero ha (show (twist E ^ i) b ≠ 0 from fun h => hb ((twist E ^ i).injective (h.trans (map_zero _).symm)))) ht.symm

local instance objDomain (E : Type) [Field E] [Algebra Ftwo E] [Finite E] : IsDomain (Obj E) :=
  NoZeroDivisors.to_isDomain _

def objDiv (E : Type) [Field E] [Algebra Ftwo E] [Finite E] : DivisionRing (Obj E) :=
  divisionRingOfFiniteDimensional Series (Obj E)

lemma coeff_comm_single (x : Obj E) (j : ℕ) (b : E)
    (hc : elem j b * x = x * elem j b) (k : ℤ) :
    op j b * x.val.coeff k = x.val.coeff k * op j b := by
  have he : single (j : ℤ) (op j b) * x.val = x.val * single (j : ℤ) (op j b) :=
    congrArg Subtype.val hc
  have h := congrArg (fun w : Ambient E => w.coeff (k+j)) he
  simpa only [coeff_single_mul, coeff_mul_single, add_sub_cancel_right] using h

lemma bit_coeff (x : Obj E) (hc : elem 1 1 * x = x * elem 1 1)
    (i : Fin (deg E)) (k : ℤ) :
    x.val.coeff (↑i.val + ↑(deg E) * k) = 0 ∨
    x.val.coeff (↑i.val + ↑(deg E) * k) = op i (1 : E) := by
  obtain ⟨a,h⟩ := at_residue x i k
  have he := coeff_comm_single x 1 1 hc (↑i.val + ↑(deg E) * k)
  rw [h] at he ⊢
  have ht := DFunLike.congr_fun he 1
  simp only [Module.End.mul_apply, op_apply, map_one, mul_one, one_mul, pow_one] at ht
  change a ^ Fintype.card (ZMod 2) = a at ht
  rw [ZMod.card, pow_two] at ht
  by_cases ha : a = 0
  · exact .inl (by rw [ha]; ext; simp [op_apply])
  · exact .inr (by rw [mul_left_cancel₀ ha (ht.trans (mul_one a).symm)])

open scoped Classical in
def readBit (x : Obj E) (i : Fin (deg E)) (k : ℤ) : Ftwo :=
  if x.val.coeff (↑i.val + ↑(deg E) * k) = 0 then 0 else 1

lemma bounded (x : Obj E) (i : Fin (deg E)) : BddBelow (Function.support (readBit x i)) := by
  classical
  refine ⟨min x.val.order 0, fun k hk => ?_⟩
  by_contra! hn
  have hk₀ : k ≤ -1 := by omega
  have h₁ : (i.val : ℤ) < deg E := by exact_mod_cast i.isLt
  have h₂ : (i.val : ℤ) + ↑(deg E) * k < x.val.order := by
    have h₃ : (1 : ℤ) ≤ deg E := by omega
    have h₄ : k < x.val.order := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hk₀)]
  exact hk (by simp [readBit, coeff_eq_zero_of_lt_order h₂])

def row (x : Obj E) (i : Fin (deg E)) : Series := ofSuppBddBelow _ (bounded x i)

lemma row_coeff (x : Obj E) (hc : elem 1 1 * x = x * elem 1 1)
    (i : Fin (deg E)) (k : ℤ) :
    (row x i • v i (1 : E)).coeff (↑i.val + ↑(deg E) * k) =
      x.val.coeff (↑i.val + ↑(deg E) * k) := by
  classical
  rw [v_coeff, row, coeff_ofSuppBddBelow, readBit]
  rcases bit_coeff x hc i k with h | h
  · simp [h]
  · simp [h, (op_ne (i := i.val)).mpr (one_ne_zero : (1 : E) ≠ 0)]

lemma row_sum (x : Obj E) (hc : elem 1 1 * x = x * elem 1 1) :
    ∑ i : Fin (deg E), row x i • elem i (1 : E) = x := by
  classical
  apply Subtype.ext
  change (ringSpace E).val (∑ i : Fin (deg E), row x i • elem i (1 : E)) = x.val
  rw [map_sum]
  simp only [map_smul]
  change ∑ i : Fin (deg E), row x i • v i (1 : E) = x.val
  apply HahnSeries.ext; funext n
  obtain ⟨i,k,rfl⟩ := split_degree E n
  rw [coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact row_coeff x hc i k
  · intro j _ hne
    exact v_other _ i.isLt j.isLt (fun h => hne (Fin.ext h.symm)) _ _

lemma row_zero (x : Obj E) (hc : ∀ u : Obj E, u*x=x*u)
    (i : Fin (deg E)) (hi : i.val ≠ 0) : row x i = 0 := by
  classical
  apply HahnSeries.ext; funext k
  rw [row, coeff_ofSuppBddBelow, coeff_zero, readBit]
  apply if_pos
  rcases bit_coeff x (hc _) i k with h | h
  · exact h
  exfalso
  have ho : i.val < orderOf (twist E) := by
    rw [twist, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact i.isLt
  apply pow_ne_one_of_lt_orderOf hi ho
  apply AlgEquiv.ext
  intro b
  have he := coeff_comm_single x 0 b (hc _) (↑i.val + ↑(deg E) * k)
  rw [h] at he
  have ht := DFunLike.congr_fun he 1
  simpa only [Module.End.mul_apply, op_apply, map_one, mul_one, one_mul, pow_zero,
    AlgEquiv.one_apply] using ht.symm

lemma center (x : Obj E) (hc : ∀ u : Obj E, u*x=x*u) :
    ∃ c : Series, algebraMap Series (Obj E) c = x := by
  let i : Fin (deg E) := ⟨0,deg_pos E⟩
  refine ⟨row x i, ?_⟩
  have h := row_sum x (hc _)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · change row x i • elem 0 (1 : E) = x at h
    rwa [elem_one, ← Algebra.algebraMap_eq_smul_one] at h
  · intro j _ hne
    rw [row_zero x hc j (fun h => hne (Fin.ext h)), zero_smul]

lemma constant_pow (a : E) (n : ℕ) : elem 0 a ^ n = elem 0 (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, elem_one]
  | succ n ih => rw [pow_succ, ih, elem_mul, pow_zero, AlgEquiv.one_apply, pow_succ, add_zero]

lemma generated (E : Type) [Field E] [Algebra Ftwo E] [Finite E] :
    ∃ y : Obj E × Obj E, Algebra.adjoin Series ({y.1,y.2} : Set (Obj E)) = ⊤ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  let R := Algebra.adjoin Series ({elem 0 (g : E),elem 1 1} : Set (Obj E))
  have h₀ : elem 0 (g : E) ∈ R := Algebra.subset_adjoin (by simp)
  have h₁ : elem 1 (1 : E) ∈ R := Algebra.subset_adjoin (by simp)
  have ha (a : E) : elem 0 a ∈ R := by
    by_cases hz : a = 0
    · rw [hz, show elem 0 (0 : E) = 0 from map_zero (elemAdd 0)]
      exact R.zero_mem
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 a hz)))
    have hp : (g : E) ^ n = a := congrArg Units.val hn
    rw [← hp, ← constant_pow]
    exact R.pow_mem h₀ _
  have he (i : ℕ) (a : E) : elem i a ∈ R := by
    have h := R.mul_mem (ha a) (R.pow_mem h₁ i)
    rwa [elem_pow, one_mul, elem_mul, zero_add, map_one, mul_one] at h
  refine ⟨(elem 0 (g : E),elem 1 1), ?_⟩
  change R = ⊤
  apply top_unique
  intro x _
  rw [← (basis E).sum_repr x]
  apply R.sum_mem
  intro p _
  rw [basis_elem]
  exact R.smul_mem (he _ _) _

lemma comm_dim (E : Type) [Field E] [Algebra Ftwo E] [Finite E] :
    finrank Series (LinearMap.ker (LinearMap.mulLeft Series (elem 1 (1 : E)) -
      LinearMap.mulRight Series (elem 1 (1 : E)))) ≤ deg E := by
  let f : Fin (deg E) → Obj E := fun i => elem i 1
  refine le_trans (Submodule.finrank_mono (t := Submodule.span Series (Set.range f)) ?_) ?_
  · intro x hx
    have h : elem 1 1 * x = x * elem 1 1 := sub_eq_zero.mp hx
    exact (Submodule.mem_span_range_iff_exists_fun Series).mpr ⟨row x,row_sum x h⟩
  · exact (finrank_range_le_card (R := Series) f).trans_eq (Fintype.card_fin _)

variable {L F : Type} [Field L] [Algebra Ftwo L] [Finite L]
  [Field F] [Algebra Ftwo F] [Finite F]

lemma twist_map (f : E →ₐ[Ftwo] L) (i : ℕ) (a : E) :
    (twist L ^ i) (f a) = f ((twist E ^ i) a) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply]
  | succ i ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    exact (map_pow f _ (Fintype.card Ftwo)).symm

lemma twist_old (f : E →ₐ[Ftwo] L) (i : ℕ) (a : E) :
    (twist L ^ (deg E * i)) (f a) = f a := by
  rw [twist_map, _root_.pow_mul, twist_deg, one_pow, AlgEquiv.one_apply]

def liftLin (f : E →ₐ[Ftwo] L) (m : ℕ) : Obj E →ₗ[Series] Obj L :=
  (basis E).constr Series (fun p => elem (m*p.1.val) (f (finBasis Ftwo E p.2)))

lemma liftLin_small (f : E →ₐ[Ftwo] L) (m : ℕ) (i : Fin (deg E)) (a : E) :
    liftLin f m (elem i a) = elem (m*i.val) (f a) := by
  let g : E →+ Obj L := (elemAdd (m*i.val)).comp (f : E →+ L)
  change liftLin f m (elemAdd i a) = g a
  rw [← expand (W := Obj E) (elemAdd (E := E) i) a, ← expand (W := Obj L) g a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change _ • liftLin f m (elem i (finBasis Ftwo E j)) = _
  rw [← basis_elem (i,j), liftLin, Basis.constr_basis]
  rfl

lemma liftLin_elem (f : E →ₐ[Ftwo] L) (m : ℕ) (hd : deg L = deg E * m)
    (i : ℕ) (a : E) : liftLin f m (elem i a) = elem (m*i) (f a) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < deg E
    · exact liftLin_small f m ⟨i,hi⟩ a
    · have := deg_pos E
      have h := ih (i - deg E) (by omega)
      have hh := congrArg (fun x => unif • x) h
      rw [← map_smul, ← elem_period, ← elem_period, hd, Nat.mul_comm (deg E),
        ← Nat.mul_add, Nat.add_sub_of_le (by omega)] at hh
      exact hh

lemma liftLin_prod (f : E →ₐ[Ftwo] L) (m : ℕ) (hd : deg L = deg E * m)
    (hm : m = deg E + 1) (i j : ℕ) (a b : E) :
    liftLin f m (elem i a * elem j b) = liftLin f m (elem i a) * liftLin f m (elem j b) := by
  have ht : twist E ^ (m*i) = twist E ^ i := by
    rw [_root_.pow_mul, hm, pow_succ, twist_deg, one_mul]
  rw [elem_mul, liftLin_elem f m hd, liftLin_elem f m hd, liftLin_elem f m hd,
    elem_mul, twist_map, ht, map_mul, Nat.mul_add]

lemma liftLin_mul (f : E →ₐ[Ftwo] L) (m : ℕ) (hd : deg L = deg E * m)
    (hm : m = deg E + 1) (x y : Obj E) :
    liftLin f m (x*y) = liftLin f m x * liftLin f m y := by
  rw [← (basis E).sum_repr x, ← (basis E).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, basis_elem, liftLin_prod f m hd hm]

def liftHom (f : E →ₐ[Ftwo] L) (m : ℕ) (hd : deg L = deg E * m)
    (hm : m = deg E + 1) : Obj E →ₐ[Series] Obj L :=
  AlgHom.ofLinearMap (liftLin f m)
    (by rw [← elem_one, liftLin_elem f m hd, mul_zero, map_one, elem_one])
    (liftLin_mul f m hd hm)

def column (g : F →ₐ[Ftwo] L) (d : ℕ) (p : Idx F) : Obj L :=
  elem (d*p.1.val) (g (finBasis Ftwo F p.2))

lemma col_indep (g : F →ₐ[Ftwo] L) (d : ℕ) (hd : deg L = d * deg F) (hp : 0 < d) :
    LinearIndependent Series (column g d) := by
  apply LinearIndependent.of_comp (ringSpace L).val.toLinearMap
  exact v_indep (fun i : Fin (deg F) => d*i.val)
    (fun _ _ h => Fin.ext (mul_left_cancel₀ hp.ne' h))
    (fun i => hd.symm ▸ Nat.mul_lt_mul_of_pos_left i.isLt hp)
    (g.toLinearMap ∘ finBasis Ftwo F) ((finBasis Ftwo F).linearIndependent.map'
      g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective))

lemma col_comm (g : F →ₐ[Ftwo] L) (f : E →ₐ[Ftwo] L) (hd : deg L = deg E * deg F)
    (hm : deg F = deg E + 1) (p : Idx F) (x : Obj E) :
    column g (deg E) p * liftHom f (deg F) hd hm x =
      liftHom f (deg F) hd hm x * column g (deg E) p := by
  change column g (deg E) p * liftLin f (deg F) x =
    liftLin f (deg F) x * column g (deg E) p
  rw [← (basis E).sum_repr x, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, basis_elem,
    liftLin_elem f _ hd, column, elem_mul, elem_mul, twist_old, twist_old, add_comm, mul_comm (g _) (f _)]

def arena (E : Type) [Field E] [Algebra Ftwo E] [Finite E] : Arena Series :=
  ⟨Obj E, objDiv E, (ringSpace E).algebra, objFinite E⟩

lemma rich (E : Type) [Field E] [Algebra Ftwo E] [Finite E] : Full (arena E) :=
  fullOfCenter _ (generated E) center

lemma grows (hd : deg L = deg E * deg F) (hm : deg F = deg E + 1) :
    Nonempty (Growth unif (arena E) (arena L)) := by
  have h₁ : finrank Ftwo E ∣ finrank Ftwo L := ⟨deg F,hd⟩
  have h₂ : finrank Ftwo F ∣ finrank Ftwo L := ⟨deg E,hd.trans (Nat.mul_comm _ _)⟩
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h₁
  obtain ⟨g⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h₂
  have hx : Fintype.card (Idx F) * finrank Series (Obj E) = finrank Series (Obj L) := by
    rw [obj_dim, obj_dim]
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, hd]
    ring
  obtain ⟨e,he,he'⟩ := coords (B := arena L) (rich E) (liftHom f _ hd hm) (column g (deg E))
    (col_indep g (deg E) hd (deg_pos E)) (col_comm g f hd hm) hx
  refine ⟨⟨Idx F, inferInstance, liftHom f _ hd hm, e, he, he', elem 1 (1 : L), deg L,
    deg_pos L, ?_, (comm_dim L).trans_lt ?_⟩⟩
  · change elem 1 (1 : L) ^ deg L = algebraMap Series (Obj L) unif
    rw [elem_pow, one_mul, elem_deg]
  · simp only [Idx, Fintype.card_prod, Fintype.card_fin, hd]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (deg_pos F)

def family : Supply Series unif where
  ok B := ∃ d : ℕ, B = arena (GaloisField 2 d)
  first := ⟨_,1,rfl⟩
  full := by
    rintro _ ⟨d,rfl⟩
    exact rich _
  grow := by
    rintro _ ⟨d,rfl⟩
    let E := GaloisField 2 d
    let F := GaloisField 2 (deg E + 1)
    let n := deg E * deg F
    have hn : 0 < n := Nat.mul_pos (deg_pos E) (deg_pos F)
    have hf : deg F = deg E + 1 := GaloisField.finrank 2 (Nat.succ_ne_zero _)
    have hl : deg (GaloisField 2 n) = deg E * deg F := GaloisField.finrank 2 hn.ne'
    exact ⟨_,⟨n,rfl⟩,grows (E := E) (F := F) hl hf⟩

end Cyclic

lemma models :
    ∃ (K : Type) (k : NontriviallyNormedField K) (c : CompleteSpace K) (t : K),
      t ≠ 0 ∧ DenseScalars t ∧ (Injective fun i : ℕ => t ^ i) ∧ Nonempty (Supply K t) :=
  ⟨Series, seriesNorm, LaurentSeries.instLaurentSeriesComplete, unif,
    unif_ne, seriesDense, unif_inj, ⟨Cyclic.family⟩⟩

end
end Skew
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277642.main) := by
  obtain ⟨K, k, c, t, ht, hd, hpow, ⟨D⟩⟩ := Skew.models
  exact Skew.buildCounterexample D hpow (fun _ => Skew.extend D hd ht)
