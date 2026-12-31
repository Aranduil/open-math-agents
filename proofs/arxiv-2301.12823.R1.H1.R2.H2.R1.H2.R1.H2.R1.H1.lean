import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

namespace PrimeTorsion
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

variable {K : Type} [Field K] {V : Affine K}

/-- The relation also allows both entries to vanish. -/
def Represents (P : V.Point) (a b : K) : Prop :=
  if P = 0 then b = 0 else a = P.xRep 0 * b

lemma double (P : V.Point) (hP : P ≠ 0) (a b : K)
    (ha : a = P.xRep 0 * b) :
    Represents (P + P)
      (a ^ 4 - V.b₄ * a ^ 2 * b ^ 2 - 2 * V.b₆ * a * b ^ 3 - V.b₈ * b ^ 4)
      (4 * a ^ 3 * b + V.b₂ * a ^ 2 * b ^ 2 + 2 * V.b₄ * a * b ^ 3 + V.b₆ * b ^ 4) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    change a = x * b at ha
    subst a
    have he := (equation_iff ..).mp h.1
    have hd : 4 * (x*b)^3*b + V.b₂*(x*b)^2*b^2 + 2*V.b₄*(x*b)*b^3 + V.b₆*b^4 =
        (y - V.negY x y)^2 * b^4 := by
      unfold b₂ b₄ b₆ negY
      linear_combination -4 * b^4 * he
    rw [hd]
    unfold Represents
    by_cases e : y = V.negY x y
    · rw [Point.add_self_of_Y_eq e, if_pos rfl, sub_eq_zero.mpr e]
      ring
    rw [Point.add_self_of_Y_ne e, if_neg (Point.some_ne_zero _)]
    simp only [Point.xRep_some, Matrix.cons_val_zero, addX, slope_of_Y_ne rfl e]
    have hn := sub_ne_zero.mpr e
    field_simp
    unfold negY b₄ b₆ b₈
    linear_combination (V.a₁^2 + 4*V.a₂ + 8*x) * b^4 * he

lemma differential (P Q : V.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (hd : P - Q ≠ 0)
    (a b c d : K) (ha : a = P.xRep 0 * b) (hc : c = Q.xRep 0 * d) :
    Represents (P + Q)
      (2 * (a*d + c*b) * (a*c) + V.b₂ * (a*c) * (b*d) +
        V.b₄ * (a*d + c*b) * (b*d) + V.b₆ * (b*d)^2 -
        (P-Q).xRep 0 * (a*d - c*b)^2)
      ((a*d - c*b)^2) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some u v k =>
      change a = x * b at ha
      change c = u * d at hc
      subst a c
      unfold Represents
      by_cases e : x = u
      · rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp e with he | he
        · exact (hd (sub_eq_zero.mpr he)).elim
        rw [if_pos (eq_neg_iff_add_eq_zero.mp he)]
        rw [show x*b*d - u*d*b = 0 by rw [e]; ring, zero_pow (by decide : 2 ≠ 0)]
      rw [sub_eq_add_neg (Point.some x y h) (Point.some u v k), Point.neg_some, Point.add_some (fun f => e f.1),
        Point.add_some (fun f => e f.1), if_neg (Point.some_ne_zero _)]
      simp only [Point.xRep_some, Matrix.cons_val_zero, addX, slope_of_X_ne e]
      have hn := sub_ne_zero.mpr e
      rw [show x*b*d - u*d*b = (x-u)*b*d by ring]
      field_simp
      unfold negY b₂ b₄ b₆
      have he := (equation_iff ..).mp h.1
      have ke := (equation_iff ..).mp k.1
      linear_combination -2 * b^2 * d^2 * he - 2 * b^2 * d^2 * ke

/-- Track a degree bound and the coefficient at that bound together. -/
def Top (A : K[X]) (i : ℕ) (a : K) : Prop :=
  A.natDegree ≤ i ∧ A.coeff i = a

namespace Top
variable {A B : K[X]} {i j : ℕ} {a b : K}

lemma mul (h : Top A i a) (k : Top B j b) : Top (A * B) (i + j) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1), by
    rw [coeff_mul_add_eq_of_natDegree_le h.1 k.1, h.2, k.2]⟩

lemma add (h : Top A i a) (k : Top B i b) : Top (A + B) i (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 k.1), by rw [coeff_add, h.2, k.2]⟩

lemma sub (h : Top A i a) (k : Top B i b) : Top (A - B) i (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 k.1), by rw [coeff_sub, h.2, k.2]⟩

lemma align (h : Top A i a) (e : i = j) : Top A j a := e ▸ h

lemma lower (h : Top A i a) (e : i < j) : Top A j 0 :=
  ⟨h.1.trans e.le, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt e)⟩

lemma pow (h : Top A i a) (n : ℕ) : Top (A ^ n) (i * n) (a ^ n) := by
  induction n with
  | zero => simp [Top]
  | succ n ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul h

lemma const (a : K) : Top (C a) 0 a := by simp [Top]
lemma var : Top (X : K[X]) 1 1 := by simp [Top]

end Top

/-- Only points of exact order n are needed, and only multiples up to n. -/
def Formula (V : Affine K) (n m : ℕ) : Prop :=
  ∃ (i : ℕ) (A B : K[X]), i + 1 = m^2 ∧ Top A (i+1) 1 ∧ Top B i ((m:K)^2) ∧
    ∀ P : V.Point, addOrderOf P = n →
      Represents (m • P) (A.eval (P.xRep 0)) (B.eval (P.xRep 0))

lemma nonzeroMul {P : V.Point} {n m : ℕ} (ho : addOrderOf P = n)
    (hm : 0 < m) (lt : m < n) : m • P ≠ 0 := by
  intro h
  exact lt.not_ge (ho ▸ addOrderOf_le_of_nsmul_eq_zero hm h : n ≤ m)

lemma twice {n m : ℕ} (hm : 0 < m) (lt : m < n) (h : Formula V n m) :
    Formula V n (m+m) := by
  obtain ⟨i,A,B,hi,ha,hb,ev⟩ := h
  refine ⟨4*i+3,
    A^4 - C V.b₄ * A^2 * B^2 - C (2*V.b₆) * A * B^3 - C V.b₈ * B^4,
    C 4 * A^3 * B + C V.b₂ * A^2 * B^2 + C (2*V.b₄) * A * B^3 + C V.b₆ * B^4,
    by nlinarith, ?_, ?_, ?_⟩
  · have ht := ((((ha.pow 4).align (show (i+1)*4 = 4*i+3+1 by omega)).sub
      ((((Top.const V.b₄).mul (ha.pow 2)).mul (hb.pow 2)).lower (by omega))).sub
      ((((Top.const (2*V.b₆)).mul ha).mul (hb.pow 3)).lower (by omega))).sub
      (((Top.const V.b₈).mul (hb.pow 4)).lower (by omega))
    simpa only [one_pow, sub_zero] using ht
  · have ht := ((((((Top.const (4 : K)).mul (ha.pow 3)).mul hb).align
      (show 0+(i+1)*3+i = 4*i+3 by omega)).add
      ((((Top.const V.b₂).mul (ha.pow 2)).mul (hb.pow 2)).lower (by omega))).add
      ((((Top.const (2*V.b₄)).mul ha).mul (hb.pow 3)).lower (by omega))).add
      (((Top.const V.b₆).mul (hb.pow 4)).lower (by omega))
    rw [Nat.cast_add, show ((m:K)+m)^2 = 4 * 1^3 * (m:K)^2 + 0 + 0 + 0 by ring]
    exact ht
  intro P hp
  have ne := nonzeroMul hp hm lt
  have e := ev P hp
  rw [Represents, if_neg ne] at e
  simp only [add_smul, eval_sub, eval_add, eval_mul, eval_C, eval_pow]
  exact double _ ne _ _ e

lemma consecutive {n m : ℕ} (hm : 0 < m) (lt : m+1 < n)
    (h : Formula V n (m+1)) (k : Formula V n m) : Formula V n (m+1+m) := by
  obtain ⟨i,A,B,hi,ha,hb,ev⟩ := h
  obtain ⟨j,D,E,hj,hc,hd,ev'⟩ := k
  let s := A * D
  let t := A * E + D * B
  let u := B * E
  let w := (A * E - D * B)^2
  have hs : Top s (i+j+2) 1 := by
    simpa only [mul_one] using (ha.mul hc).align (show i+1+(j+1) = i+j+2 by omega)
  have h1 := (ha.mul hd).align (show i+1+j = i+j+1 by omega)
  have h2 := (hc.mul hb).align (show j+1+i = i+j+1 by omega)
  have ht : Top t (i+j+1) ((m:K)^2 + ((m:K)+1)^2) := by
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using h1.add h2
  have hu := hb.mul hd
  have hw : Top w ((i+j+1)*2) ((↑(m+1+m : ℕ) : K)^2) := by
    have hw' := (h1.sub h2).pow 2
    rw [show (↑(m+1+m : ℕ) : K)^2 = (1 * (m:K)^2 - 1 * (↑(m+1 : ℕ) : K)^2)^2 by
      push_cast
      ring]
    exact hw'
  refine ⟨(i+j+1)*2, C 2 * t * s + C V.b₂ * s * u + C V.b₄ * t * u +
    C V.b₆ * u^2 - X * w, w, by nlinarith, ?_, hw, ?_⟩
  · have hl := (((Top.const (2 : K)).mul ht).mul hs).align
      (show 0+(i+j+1)+(i+j+2) = (i+j+1)*2+1 by omega)
    have hl' := (((hl.add ((((Top.const V.b₂).mul hs).mul hu).lower (by omega))).add
      ((((Top.const V.b₄).mul ht).mul hu).lower (by omega))).add
      (((Top.const V.b₆).mul (hu.pow 2)).lower (by omega))).sub
      ((Top.var.mul hw).align (by omega))
    rw [show 2 * ((m:K)^2 + ((m:K)+1)^2) * 1 + 0 + 0 + 0 -
        1 * (↑(m+1+m : ℕ) : K)^2 = 1 by push_cast; ring] at hl'
    exact hl'
  intro P hp
  have ne := nonzeroMul hp (Nat.succ_pos m) lt
  have ne' := nonzeroMul hp hm (by omega)
  have e := ev P hp
  have f := ev' P hp
  rw [Represents, if_neg ne] at e
  rw [Represents, if_neg ne'] at f
  have diff : (m+1) • P - m • P = P := by rw [succ_nsmul, add_sub_cancel_left]
  have nz : (m+1) • P - m • P ≠ 0 := by
    rw [diff]
    simpa only [one_smul] using nonzeroMul hp (show 0 < 1 by decide) (by omega)
  have r := differential _ _ ne ne' nz _ _ _ _ e f
  rw [diff] at r
  rw [add_smul]
  simp only [s, t, u, w, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  exact r

lemma formula (V : Affine K) (n m : ℕ) (hn : 1 < n) (hm : 0 < m) (le : m ≤ n) : Formula V n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · subst m
      refine ⟨0, X, 1, rfl, Top.var, by simp [Top], ?_⟩
      intro P hp
      have ne : P ≠ 0 := by
        intro h
        rw [h, addOrderOf_zero] at hp
        omega
      simp [Represents, ne]
    obtain ⟨k, e | e⟩ : ∃ k : ℕ, m = k+k ∨ m = k+1+k := ⟨m/2, by omega⟩
    · subst m
      exact twice (by omega) (by omega) (ih k (by omega) (by omega) (by omega))
    · subst m
      exact consecutive (by omega) (by omega)
        (ih (k+1) (by omega) (by omega) (by omega)) (ih k (by omega) (by omega) (by omega))

lemma vanishing (V : Affine K) {n : ℕ} [Fact n.Prime] (hn : (n:K) ≠ 0) :
    ∃ B : K[X], B ≠ 0 ∧ B.natDegree < n^2 ∧
      ∀ P : V.Point, P ≠ 0 → n • P = 0 → B.IsRoot (P.xRep 0) := by
  obtain ⟨i, A, B, hi, _, hb, ev⟩ := formula V n n (Fact.out : n.Prime).one_lt (Fact.out : n.Prime).pos le_rfl
  refine ⟨B, ?_, by have := hb.1; omega, ?_⟩
  · intro h
    have he := hb.2
    rw [h, coeff_zero] at he
    exact pow_ne_zero 2 hn he.symm
  intro P hP h
  have e := ev P (addOrderOf_eq_prime h hP)
  rw [Represents, if_pos h] at e
  exact e

lemma bound (V : Affine K) {n : ℕ} [Fact n.Prime] (hn : (n:K) ≠ 0) :
    let T := (n • AddMonoidHom.id V.Point).ker
    Finite T ∧ Nat.card T < n^3 := by
  intro T
  obtain ⟨B,hB,deg,ev⟩ := vanishing V hn
  have hf := (finite_setOfPred_isRoot hB).preimage' (f := fun P : V.Point => P.xRep 0)
    (fun x _ => OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1.xFiber V x)
  have fin : (T : Set V.Point).Finite := by
    apply (hf.insert 0).subset
    intro P hp
    by_cases e : P = 0
    · exact Set.mem_insert_iff.mpr (.inl e)
    exact Set.mem_insert_of_mem _ (ev P e hp)
  let _ : Finite T := fin.to_subtype
  let _ := Fintype.ofFinite T
  refine ⟨inferInstance, ?_⟩
  let f : T → K := fun P => P.val.xRep 0
  let S : Finset T := Finset.univ.erase 0
  have nz (P : T) (hp : P ∈ S) : P.val ≠ 0 :=
    fun h => (Finset.mem_erase.mp hp).1 (Subtype.ext h)
  have maps (P : T) (hp : P ∈ S) : f P ∈ B.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hB).mpr (ev P.val (nz P hp) P.property))
  have fibers (x : K) (_ : x ∈ B.roots.toFinset) :
      (S.filter fun P => f P = x).card ≤ 2 := by
    by_cases he : ∃ P ∈ S, f P = x
    · obtain ⟨P,hp,e⟩ := he
      have sub : (S.filter fun Q => f Q = x) ⊆ {P,-P} := by
        intro Q hq
        obtain ⟨hq,eq⟩ := Finset.mem_filter.mp hq
        have same : Q.val.xRep = P.val.xRep := by
          have a := nz P hp
          have b := nz Q hq
          have eq' : Q.val.xRep 0 = P.val.xRep 0 := eq.trans e.symm
          revert a b eq'
          cases P.val <;> cases Q.val <;> simp [← Point.zero_def]
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact (Point.xRep_eq_xRep_iff.mp same).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le P {-P}).trans (by simp))
    · have emp : (S.filter fun P => f P = x) = ∅ := by
        ext P
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => he ⟨P, h.1, h.2⟩
      rw [emp]
      simp
  have h := Finset.card_le_mul_card_image_of_maps_to maps 2 fibers
  have hr := B.roots.toFinset_card_le.trans (card_roots' B)
  have hs : S.card + 1 = Nat.card T := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_erase_add_one (Finset.mem_univ (0:T))
  have ht := Nat.mul_le_mul_left (n^2) (Fact.out : n.Prime).two_le
  rw [← pow_succ] at ht
  exact lt_of_lt_of_le (by omega) ht

lemma shortSum {G : Type} [AddCommGroup G] {n : ℕ} [Module (ZMod n) G]
    {d : ℕ} (hd : d ≤ 2) (v : Fin d → G) :
    ∃ P Q : G, ∀ f : Fin d → ZMod n, ∃ a b : ZMod n,
      ∑ i, f i • v i = a • P + b • Q := by
  interval_cases d
  · exact ⟨0,0,fun f => ⟨0,0,by simp⟩⟩
  · exact ⟨v 0,0,fun f => ⟨f 0,0,by simp⟩⟩
  · exact ⟨v 0,v 1,fun f => ⟨f 0,f 1,Fin.sum_univ_two _⟩⟩

lemma generators {G : Type} [AddCommGroup G] {n : ℕ} [Fact n.Prime]
    [Finite G] (kill : ∀ P : G, n • P = 0) (small : Nat.card G < n^3) :
    ∃ P Q : G, ∀ R : G, ∃ a b : ℤ, R = a • P + b • Q := by
  let _ := Fintype.ofFinite G
  let _ := AddCommGroup.zmodModule kill
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod n), ZMod.card] at small
  have hd : Module.finrank (ZMod n) G ≤ 2 := by
    by_contra! big
    exact small.not_ge (Nat.pow_le_pow_right (Fact.out : n.Prime).pos big)
  let v := Module.finBasis (ZMod n) G
  obtain ⟨P,Q,h⟩ := shortSum (n := n) hd v
  refine ⟨P,Q,fun R => ?_⟩
  obtain ⟨a,b,e⟩ := h (v.repr R)
  rw [v.sum_repr] at e
  refine ⟨a.cast,b.cast,?_⟩
  rw [← Int.cast_smul_eq_zsmul (ZMod n), ← Int.cast_smul_eq_zsmul (ZMod n),
    ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]
  exact e

end PrimeTorsion

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro W p _ _ _ K _ _ _ n hn lt
  classical
  let _ : Fact n.Prime := ⟨hn⟩
  let V := (W.baseChange K).toAffine
  let T := (n • AddMonoidHom.id V.Point).ker
  obtain ⟨fin,small⟩ := PrimeTorsion.bound V
    (CharP.cast_ne_zero_of_ne_of_prime K hn (Ne.symm lt.ne))
  have kill (P : T) : n • P = 0 := Subtype.ext P.property
  obtain ⟨P,Q,gen⟩ := PrimeTorsion.generators kill small
  refine ⟨P.val,Q.val,P.property,Q.property,fun R hR => ?_⟩
  obtain ⟨a,b,e⟩ := gen ⟨R,hR⟩
  exact ⟨a,b,congrArg Subtype.val e⟩
