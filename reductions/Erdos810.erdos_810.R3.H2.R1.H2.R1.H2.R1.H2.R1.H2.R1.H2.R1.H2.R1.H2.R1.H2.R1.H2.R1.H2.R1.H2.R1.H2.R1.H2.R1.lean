import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 via signed sums of three marked corners

A single scalar test uses one sign per row and per column. It sees
one cross at a time. The excess of its second moment over the sum of
squared coefficients pays for mutual arcs. Extra collisions between
diagonals have the right sign. Weighted neighborhood deletion extracts
a safe set. The converse preserves the square, K and the threshold.
H1 is proved here. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- The projections need not even separate the points. -/
def H1 : Prop :=
  ∀ (X I : Type) [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (r c : X → I) (w : X → ℝ) (A : X → X → ℝ),
    (∀ x, 0 < w x) → (∀ x y, A x y = 0 ∨
      (A x y = w x ∧ r x ≠ r y ∧ c x ≠ c y)) →
    ∃ U : Finset X, (∀ x ∈ U, ∀ y ∈ U, A x y * A y x = 0) ∧
      let s := fun (u : I → Bool) (i : I) => if u i then (1 : ℝ) else -1
      let D := (Fintype.card (I → Bool) : ℝ)^2
      D * (∑ x, w x)^2 ≤ U.card *
        (D * ((∑ x, w x ^ 2) - ∑ x, ∑ y, A x y ^ 2) +
          ∑ u, ∑ v, (∑ x, ∑ y, A x y *
            (s u (r x) * s u (r y)) * (s v (c x) * s v (c y)))^2)

/-- No test of simultaneous occupancy of the two crosses. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2 * q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n)) (w : ↥T → ℝ),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      (∀ x, 0 < w x) ∧ 0 < (∑ x, w x) ∧
      let r := fun x : ↥T => x.val.1
      let c := fun x : ↥T => x.val.2
      let A := fun x y : ↥T =>
        if x ≠ y ∧ L (r x) (c x) = L (r y) (c y) ∧ (r x,c y) ∈ T then w x else 0
      let s := fun (u : Fin n → Bool) (i : Fin n) => if u i then (1 : ℝ) else -1
      let D := (Fintype.card (Fin n → Bool) : ℝ)^2
      (n : ℝ)^2 * (D * ((∑ x, w x ^ 2) - ∑ x, ∑ y, A x y ^ 2) +
          ∑ u, ∑ v, (∑ x, ∑ y, A x y *
            (s u (r x) * s u (r y)) * (s v (c x) * s v (c y)))^2)
        ≤ K * (D * (∑ x, w x)^2)

variable {X I : Type} [DecidableEq X] [DecidableEq I]

theorem combine {a e x y : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : x^2 ≤ a * e) :
    (x+y)^2 ≤ (a+1)*(e+y^2) := by
  rcases ha.eq_or_lt with h0 | hp
  · subst a
    have hx : x = 0 := by nlinarith
    simp [hx, he]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [sq_nonneg (a*y-x), mul_le_mul_of_nonneg_left h (add_nonneg ha zero_le_one)]

/-- Greedy packing using the original closed neighborhood weights d. -/
theorem pack (A : X → X → ℝ) (w d : X → ℝ) (hw : ∀ x, 0 < w x)
    (hd : ∀ x, 0 ≤ d x) (diag : ∀ x, A x x = 0)
    (bound : ∀ (S : Finset X) x, (∑ y ∈ S with y = x ∨ A x y * A y x ≠ 0, w y) ≤ d x)
    (S : Finset X) :
    ∃ U : Finset X, U ⊆ S ∧ (∀ x ∈ U, ∀ y ∈ U, A x y * A y x = 0) ∧
      (∑ x ∈ S, w x)^2 ≤ U.card * ∑ x ∈ S, w x * d x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨v,hv,lo⟩ := exists_min_image S d ne
    let B := S.filter fun y => y = v ∨ A v y * A y v ≠ 0
    have sub : B ⊆ S := filter_subset _ _
    have vb : v ∈ B := mem_filter.mpr ⟨hv,Or.inl rfl⟩
    have small : S \ B ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 vb⟩
    obtain ⟨U,us,ok,cost⟩ := ih _ small
    have vu : v ∉ U := fun h => (mem_sdiff.mp (us h)).2 vb
    have out (x) (hx : x ∈ U) : A v x * A x v = 0 := by
      obtain ⟨xs,xb⟩ := mem_sdiff.mp (us hx)
      by_contra h
      exact xb (mem_filter.mpr ⟨xs,Or.inr h⟩)
    refine ⟨insert v U, insert_subset hv (Subset.trans us sdiff_subset),?_,?_⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hxu <;> rcases mem_insert.mp hy with rfl | hyu
      · rw [diag,zero_mul]
      · exact out _ hyu
      · rw [mul_comm]; exact out _ hxu
      · exact ok _ hxu _ hyu
    have pay : (∑ x ∈ B, w x)^2 ≤ ∑ x ∈ B, w x * d x := by
      rw [sq, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        ((bound S v).trans (lo x (sub hx))) (hw x).le
    rw [card_insert_of_notMem vu,Nat.cast_add,Nat.cast_one,← sum_sdiff sub,← sum_sdiff (f := fun x => w x * d x) sub]
    exact (combine (y := ∑ x ∈ B, w x) (by positivity)
      (sum_nonneg fun x _ => mul_nonneg (hw x).le (hd x)) cost).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl pay) (by positivity))

variable [Fintype I]

/-- Flip the sign at a coordinate appearing once. -/
theorem cancel (a b c d : I) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) :
    let s := fun (u : I → Bool) (i : I) => if u i then (1 : ℝ) else -1
    ∑ u, (s u a * s u b) * (s u c * s u d) = 0 := by
  intro s
  let F : Equiv.Perm (I → Bool) := Equiv.piCongrRight fun i =>
    if i = a then Equiv.swap true false else Equiv.refl Bool
  have flip (u : I → Bool) : s (F u) a = -s u a := by
    change (if (if a = a then Equiv.swap true false else Equiv.refl Bool) (u a)
      then (1 : ℝ) else -1) = -(if u a then 1 else -1)
    cases u a <;> simp
  have keep (u : I → Bool) (i) (h : a ≠ i) : s (F u) i = s u i := by
    have e : F u i = u i := by
      change (if i = a then Equiv.swap true false else Equiv.refl Bool) (u i) = u i
      rw [if_neg h.symm]; rfl
    simp [s,e]
  have e := Equiv.sum_comp F (fun u => s u a * s u b * (s u c * s u d))
  simp only [flip, fun u => keep u b ab, fun u => keep u c ac, fun u => keep u d ad,
    neg_mul, sum_neg_distrib] at e
  linarith

theorem orthogonal (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    let s := fun (u : I → Bool) (i : I) => if u i then (1 : ℝ) else -1
    (∑ u, (s u a * s u b) * (s u c * s u d)) =
      if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (Fintype.card (I → Bool) : ℝ) else 0 := by
  intro s
  split
  next h =>
    have one (u : I → Bool) (i j) : s u i * s u j * (s u i * s u j) = 1 := by
      unfold s
      split <;> split <;> norm_num
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [one]
    · simp_rw [show ∀ u, s u a * s u b * (s u b * s u a) = 1 from
        fun u => by rw [mul_comm (s u b) (s u a),one]]
      simp
  next h =>
    by_cases H : a ≠ c ∧ a ≠ d
    · exact cancel a b c d ab H.1 H.2
    have bc : b ≠ c := by grind
    have bd : b ≠ d := by grind
    simp_rw [show ∀ u, s u a * s u b = s u b * s u a from fun _ => mul_comm _ _]
    exact cancel b a c d ab.symm bc bd

theorem expand {P : Type} [Fintype P] (f g : (I → Bool) → P → ℝ) (a : P → ℝ) :
    (∑ u, ∑ v, (∑ p, a p * f u p * g v p)^2) =
      ∑ p, ∑ q, a p * a q * (∑ u, f u p * f u q) * (∑ v, g v p * g v q) := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ v, (∑ u, ∑ p, ∑ q, a p * f u p * g v p * (a q * f u q * g v q)) =
    ∑ p, ∑ q, ∑ u, a p * f u p * g v p * (a q * f u q * g v q) by
      intro v; rw [sum_comm]; apply sum_congr rfl; intros; rw [sum_comm]]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  ring

variable [Fintype X]

omit [DecidableEq X] in
/-- The exact moment. Two terms agree when they have the same unordered
row pair and the same unordered column pair. -/
theorem moment (r c : X → I) (A : X → X → ℝ)
    (valid : ∀ x y, A x y ≠ 0 → r x ≠ r y ∧ c x ≠ c y) :
    let s := fun (u : I → Bool) (i : I) => if u i then (1 : ℝ) else -1
    let D := (Fintype.card (I → Bool) : ℝ)^2
    let M := fun p q : X × X =>
        ((r p.1 = r q.1 ∧ r p.2 = r q.2) ∨ (r p.1 = r q.2 ∧ r p.2 = r q.1)) ∧
        ((c p.1 = c q.1 ∧ c p.2 = c q.2) ∨ (c p.1 = c q.2 ∧ c p.2 = c q.1))
    (∑ u, ∑ v, (∑ x, ∑ y, A x y *
          (s u (r x) * s u (r y)) * (s v (c x) * s v (c y)))^2) =
      D * ∑ p, ∑ q, if M p q then A p.1 p.2 * A q.1 q.2 else 0 := by
  intro s D M
  let B := fun (h : X → I) (u : I → Bool) (p : X × X) => s u (h p.1) * s u (h p.2)
  have e := expand (B r) (B c) (fun p => A p.1 p.2)
  simp only [Fintype.sum_prod_type] at e
  rw [e]
  conv_rhs => simp only [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
  by_cases xy : A x y = 0
  · simp [xy]
  by_cases zt : A z t = 0
  · simp [zt]
  obtain ⟨rx,cx⟩ := valid x y xy
  obtain ⟨rz,cz⟩ := valid z t zt
  dsimp only [B,M,s,D]
  rw [orthogonal _ _ _ _ rx rz,orthogonal _ _ _ _ cx cz]
  split_ifs <;> first | ring1 | grind

/-- Only the direct and reversed pairs are needed for the lower bound. -/
theorem collisions (A : X → X → ℝ) (nn : ∀ x y, 0 ≤ A x y)
    (diag : ∀ x, A x x = 0) (M : X × X → X × X → Prop) [DecidableRel M]
    (same : ∀ p, M p p) (rev : ∀ p, M p p.swap) :
    (∑ x, ∑ y, A x y ^ 2) + (∑ x, ∑ y, A x y * A y x) ≤
      ∑ p, ∑ q, if M p q then A p.1 p.2 * A q.1 q.2 else 0 := by
  have le (p : X × X) : A p.1 p.2 ^ 2 + A p.1 p.2 * A p.2 p.1 ≤
      ∑ q, if M p q then A p.1 p.2 * A q.1 q.2 else 0 := by
    by_cases h : p = p.swap
    · have eq : p.1 = p.2 := congrArg Prod.fst h
      simp [eq,diag]
    have sub : ({p,p.swap} : Finset (X × X)) ⊆ univ := subset_univ _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
      split; exacts [mul_nonneg (nn _ _) (nn _ _),le_rfl]))
    simp [h,same,rev,sq]
  have e := sum_le_sum (s := univ) fun p _ => le p
  simpa only [Fintype.sum_prod_type, sum_add_distrib] using e

theorem extract : H1 := by
  intro X I _ _ _ _ r c w A hw ok
  have diag (x) : A x x = 0 := (ok x x).resolve_right (fun h => h.2.1 rfl)
  have nn (x y) : 0 ≤ A x y := by
    rcases ok x y with z|⟨h,_⟩
    · exact z.ge
    · rw [h]; exact (hw x).le
  let d := fun x => ∑ y with y = x ∨ A x y * A y x ≠ 0, w y
  have hd (x) : 0 ≤ d x := sum_nonneg fun i _ => (hw i).le
  have bound (S : Finset X) (x) :
      (∑ y ∈ S with y = x ∨ A x y * A y x ≠ 0, w y) ≤ d x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ S)) fun i _ _ => (hw i).le
  obtain ⟨U,_,safe,sz⟩ := pack A w d hw hd diag bound univ
  refine ⟨U,safe,?_⟩
  intro s D
  have wd (x) : w x * d x = w x ^ 2 + ∑ y, A x y * A y x := by
    have e : w x ^ 2 = ∑ y : X, if y = x then w x ^ 2 else 0 := by simp
    unfold d
    rw [sum_filter,mul_sum,e,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y = x
    · subst y; simp [diag,sq]
    rcases ok x y with xy | ⟨xy,_⟩ <;> rcases ok y x with yx | ⟨yx,_⟩ <;>
      simp [xy,yx,h,(hw x).ne',(hw y).ne']
  let M := fun p q : X × X =>
    ((r p.1 = r q.1 ∧ r p.2 = r q.2) ∨ (r p.1 = r q.2 ∧ r p.2 = r q.1)) ∧
    ((c p.1 = c q.1 ∧ c p.2 = c q.2) ∨ (c p.1 = c q.2 ∧ c p.2 = c q.1))
  have mom := moment r c A fun x y nz => ((ok x y).resolve_left nz).2
  have co := collisions A nn diag M (fun p => by simp [M]) (fun p => by simp [M])
  simp_rw [wd] at sz
  rw [sum_add_distrib] at sz
  have pd : 0 ≤ D := sq_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_left sz pd)
  rw [mul_left_comm,mom]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ pd
  linarith only [co]

theorem budget {n K u : ℕ} {E W : ℝ} (h : 0 < W)
    (size : W ≤ u * E) (cost : (n : ℝ)^2 * E ≤ K * W) : n^2 ≤ K*u := by
  have le : (n : ℝ)^2 ≤ (K : ℝ)*u := by
    apply le_of_mul_le_mul_right _ h
    calc
      _ ≤ (n : ℝ)^2 * (u * E) := mul_le_mul_of_nonneg_left size (sq_nonneg _)
      _ = u * ((n : ℝ)^2 * E) := by ring
      _ ≤ u * (K * W) := mul_le_mul_of_nonneg_left cost (by positivity)
      _ = _ := by ring
  exact_mod_cast le

theorem separate {n : ℕ} (L : Fin n → Fin n → Fin n)
    (lr : ∀ i, Function.Injective (L i)) (lc : ∀ j, Function.Injective (fun i => L i j))
    {T : Finset (Fin n × Fin n)} (x y : ↥T) (ne : x ≠ y)
    (eq : L x.val.1 x.val.2 = L y.val.1 y.val.2) :
    x.val.1 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2 := by
  constructor
  · intro h
    rw [h] at eq
    exact ne (Subtype.ext (Prod.ext h (lr _ eq)))
  · intro h
    rw [h] at eq
    exact ne (Subtype.ext (Prod.ext (lc _ eq) h))

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,w,lr,lc,hw,pos,cost⟩ := boards q hq
  let r := fun x : ↥T => x.val.1
  let c := fun x : ↥T => x.val.2
  let A := fun x y : ↥T =>
    if x ≠ y ∧ L (r x) (c x) = L (r y) (c y) ∧ (r x,c y) ∈ T then w x else 0
  let s := fun (u : Fin n → Bool) (i : Fin n) => if u i then (1 : ℝ) else -1
  let D := (Fintype.card (Fin n → Bool) : ℝ)^2
  have valid (x y) : A x y = 0 ∨ (A x y = w x ∧ r x ≠ r y ∧ c x ≠ c y) := by
    unfold A
    split
    next h => exact Or.inr ⟨rfl,separate L lr lc x y h.1 h.2.1⟩
    next => exact Or.inl rfl
  obtain ⟨V,safe,sz⟩ := take _ _ r c w A hw valid
  let U := V.map (Function.Embedding.subtype (· ∈ T))
  have dp : 0 < D := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have big : n^2 ≤ K*U.card := by
    unfold U
    rw [card_map]
    exact budget (mul_pos dp (pow_pos pos 2)) sz cost
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  have inside : U ⊆ T := by
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_map.mp he
    exact x.property
  have avoid : ∀ R ∈ F, ¬ R ⊆ U := by
    apply (OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.rectangles L lr lc U).mpr
    intro e he f hf eq a b
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hf
    by_contra h
    have ne : x ≠ y := fun d => h (congrArg _ d)
    have xy : A x y = w x := if_pos ⟨ne,eq,inside a⟩
    have yx : A y x = w y := if_pos ⟨ne.symm,eq.symm,inside b⟩
    have z := safe x hx y hy
    rw [xy,yx] at z
    exact (mul_pos (hw x) (hw y)).ne' z
  have empty : (F.filter fun R => R ⊆ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro R h
    exact avoid R (mem_filter.mp h).1 (mem_filter.mp h).2
  refine ⟨L,U,1,fun _ => U,lr,lc,by decide,fun _ _ => Subset.rfl,?_⟩
  let C := fun j : ℕ => (range (j+1)).biUnion (fun _ => U)
  change ((1 : ℕ) : ℝ)^2 * (n : ℝ)^2 ≤ (K : ℝ) *
    ∑ j ∈ range 1, ((2 * (j : ℝ) + 1) * U.card - (2 * ((1 : ℕ) : ℝ) - (2 * (j : ℝ) + 1)) *
      ∑ R ∈ F with R ⊆ U,
        ((((R ∩ C j).card - 2 : ℕ) : ℝ) - (((R ∩ (C j \ U)).card - 2 : ℕ) : ℝ)))
  rw [empty]
  simp
  exact_mod_cast big

/-- On a safe board, even the extra collisions in the moment disappear. -/
theorem clean {n : ℕ} (L : Fin n → Fin n → Fin n)
    (lr : ∀ i, Function.Injective (L i)) (lc : ∀ j, Function.Injective (fun i => L i j))
    (T : Finset (Fin n × Fin n)) (w : ↥T → ℝ)
    (safe : ∀ e ∈ T, ∀ f ∈ T, L e.1 e.2 = L f.1 f.2 →
      (e.1,f.2) ∈ T → (f.1,e.2) ∈ T → e = f) :
    let r := fun x : ↥T => x.val.1
    let c := fun x : ↥T => x.val.2
    let A := fun x y : ↥T =>
      if x ≠ y ∧ L (r x) (c x) = L (r y) (c y) ∧ (r x,c y) ∈ T then w x else 0
    let s := fun (u : Fin n → Bool) (i : Fin n) => if u i then (1 : ℝ) else -1
    let D := (Fintype.card (Fin n → Bool) : ℝ)^2
    (∑ u, ∑ v, (∑ x, ∑ y, A x y *
          (s u (r x) * s u (r y)) * (s v (c x) * s v (c y)))^2) = D * ∑ x, ∑ y, A x y ^ 2 := by
  intro r c A s D
  have arc (x y) (h : A x y ≠ 0) :
      x ≠ y ∧ L (r x) (c x) = L (r y) (c y) ∧ (r x,c y) ∈ T := by
    by_contra bad
    exact h (if_neg bad)
  have valid (x y) (h : A x y ≠ 0) : r x ≠ r y ∧ c x ≠ c y :=
    separate L lr lc x y (arc x y h).1 (arc x y h).2.1
  let M := fun p q : ↥T × ↥T =>
    ((r p.1 = r q.1 ∧ r p.2 = r q.2) ∨ (r p.1 = r q.2 ∧ r p.2 = r q.1)) ∧
    ((c p.1 = c q.1 ∧ c p.2 = c q.2) ∨ (c p.1 = c q.2 ∧ c p.2 = c q.1))
  rw [moment r c A valid]
  have unique (x y z t : ↥T) (xy : A x y ≠ 0) (zt : A z t ≠ 0)
      (m : M (x,y) (z,t)) : (x,y) = (z,t) := by
    obtain ⟨ne,eq,mark⟩ := arc x y xy
    have hole : (r y,c x) ∉ T :=
      fun h => ne (Subtype.ext (safe _ x.property _ y.property eq mark h))
    change ((r x = r z ∧ r y = r t) ∨ (r x = r t ∧ r y = r z)) ∧
      ((c x = c z ∧ c y = c t) ∨ (c x = c t ∧ c y = c z)) at m
    rcases m with ⟨⟨a,b⟩|⟨a,b⟩,⟨d,e⟩|⟨d,e⟩⟩
    · exact Prod.ext (Subtype.ext (Prod.ext a d)) (Subtype.ext (Prod.ext b e))
    · apply (hole _).elim; rw [b,d]; exact t.property
    · apply (hole _).elim; rw [b,d]; exact z.property
    · apply (hole _).elim; rw [b,d]; exact (arc z t zt).2.2
  have count (p : ↥T × ↥T) :
      (∑ q, if M p q then A p.1 p.2 * A q.1 q.2 else 0) = A p.1 p.2 ^ 2 := by
    rw [sum_eq_single p]
    · simp [M,sq]
    · intro q _ h
      split
      next m =>
        by_contra nz
        exact h (unique _ _ _ _ (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz) m).symm
      next => rfl
    · simp
  have eq := sum_congr (s₁ := univ) rfl (fun p _ => count p)
  rw [eq,Fintype.sum_prod_type]

/-- The parent tests give the same K and threshold with unit weights. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,N,S,lr,lc,hn,sub,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  have good (R) (hr : R ∈ F.filter (fun R => R ⊆ T)) : R ⊆ T ∧ R.card = 4 :=
    ⟨(mem_filter.mp hr).2,(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hr).1).1).2⟩
  obtain ⟨U,ut,avoid,sz⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extract _ T _ good N S sub
  have big : n^2 ≤ K*U.card := by
    have h : (n : ℝ)^2 ≤ (K : ℝ)*U.card := by
      apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < N) 2)
      calc
        _ ≤ _ := cost
        _ ≤ (K : ℝ)*((N : ℝ)^2*U.card) := mul_le_mul_of_nonneg_left sz (by positivity)
        _ = _ := by ring
    exact_mod_cast h
  have safe : ∀ R ∈ F, ¬ R ⊆ U :=
    fun R hr ru => avoid R (mem_filter.mpr ⟨hr,Subset.trans ru ut⟩) ru
  have pos : 0 < U.card := by
    have pn : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at big
    exact (Nat.pow_pos pn).not_ge big
  let w := fun _ : ↥U => (1 : ℝ)
  have eq := clean L lr lc U w ((OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.rectangles L lr lc U).mp safe)
  refine ⟨L,U,w,lr,lc,fun _ => one_pos,?_,?_⟩
  · simp [w,pos]
  intro r c A s D
  rw [eq]
  rw [mul_sub,sub_add_cancel]
  simp only [w,one_pow,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  have bound : (n : ℝ)^2 ≤ K * (U.card : ℝ) := by exact_mod_cast big
  calc
    _ ≤ (K * (U.card : ℝ)) * (D * U.card) :=
      mul_le_mul_of_nonneg_right bound (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
