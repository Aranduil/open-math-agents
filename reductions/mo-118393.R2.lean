import OMAStatements.S_mo_118393
import Mathlib

/-!
# Periodic billiards via separate perimeter minima

Source: MathOverflow 118393
Credit: @kumagi

We allow a different minimizing chain at every tested coordinate.
Competitors run over the entire supporting lines, even beyond the table.
Only the witnesses need to be on the closed sides.
-/

namespace OMA.R_mo_118393_R2
open OMA.S_mo_118393
open scoped RealInnerProductSpace BigOperators
open Finset
open scoped Classical

/-- At a non-grazing collision equal tangential velocities determine
the reflected velocity as soon as the speeds agree. -/
def H1 : Prop :=
  ∀ d u w : Pl, cross d u * cross d w < 0 → ‖u‖ = ‖w‖ →
    (⟪u,d⟫ = ⟪w,d⟫ ↔ w = reflectAcross d u)

theorem coords (x y : Pl) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

theorem components (x d : Pl) :
    ⟪x,d⟫^2 + (cross d x)^2 = ‖x‖^2 * ⟪d,d⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [coords,cross]
  ring

theorem specular : H1 := by
  intro d u w side speed
  have ne : d ≠ 0 := by
    intro e
    simp [e,cross] at side
  have nz : ⟪d,d⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ne)
  constructor
  · intro tang
    have g := components u d
    rw [speed,tang,← components w d] at g
    have normal : cross d u = -cross d w := by
      have sq : (cross d u)^2 = (cross d w)^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
      · rw [e] at side
        nlinarith
      exact e
    unfold reflectAcross
    ext i
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp
    simp only [cross,coords] at normal tang ⊢
    fin_cases i <;> simp <;> ring_nf
    · linear_combination -d 0 * tang - d 1 * normal
    · linear_combination -d 1 * tang + d 0 * normal
  · intro e
    rw [e,reflectAcross,inner_sub_left,real_inner_smul_left]
    field_simp
    ring

variable {n k : ℕ} {v : ZMod n → Pl}

/-- One strict half-plane contains every other open edge. -/
theorem half (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v)
    {i : ZMod n} {q : Pl} (hq : OnEdgeInterior v i q) :
    ∃ c : ℝ, ∀ j, j ≠ i → ∀ p, OnEdgeInterior v j p →
      0 < c * cross (v (i+1) - v i) (p-q) := by
  let : NeZero n := ⟨by omega⟩
  have one : (1 : ZMod n) ≠ 0 := fun e => by
    have := ZMod.one_eq_zero_iff.mp e
    omega
  have two : (2 : ZMod n) ≠ 0 := by
    intro e
    have H : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) H
    omega
  have e1 : i+1+1 ≠ i := by
    rw [add_assoc,one_add_one_eq_two]
    exact fun h => two (add_left_cancel (h.trans (add_zero i).symm))
  have e2 : i+1+1 ≠ i+1 :=
    fun h => one (add_left_cancel (h.trans (add_zero (i+1)).symm))
  let d := v (i+1) - v i
  let c := cross d (v (i+1+1) - v i)
  let f (j : ZMod n) := c * cross d (v j - v i)
  have pos (j) (h : j ≠ i) (g : j ≠ i+1) : 0 < f j :=
    (hv.2 i).2 _ _ e1 e2 h g
  have nn (j) : 0 ≤ f j := by
    by_cases h : j = i
    · simp [f,h,cross]
    by_cases g : j = i+1
    · simp [f,g,d,cross,mul_comm]
    exact (pos j h g).le
  refine ⟨c,?_⟩
  rintro j ne p ⟨t,ht,lt,rfl⟩
  obtain ⟨s,_,_,rfl⟩ := hq
  have af : c * cross d (v j + t • (v (j+1) - v j) - (v i + s • d)) =
      (1-t)*f j + t*f (j+1) := by
    simp [f,cross]
    ring
  change 0 < c * cross d (_ - (v i + s • d))
  rw [af]
  by_cases g : j = i+1
  · subst j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nn _)) (mul_pos ht (pos _ e1 e2))
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pos _ ne g)) (mul_nonneg ht.le (nn _))

theorem separate (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v)
    {i j : ZMod n} {p q : Pl} (hq : OnEdgeInterior v i q) (hp : OnEdgeInterior v j p)
    (ne : j ≠ i) : p ≠ q := by
  obtain ⟨c,h⟩ := half hn hv hq
  intro eq
  have := h j ne p hp
  simp [eq,cross] at this

theorem unit_speed {u : Pl} (ne : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

theorem bounce_iff (law : H1) (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v)
    {i j l : ZMod n} {p q r : Pl} (hq : OnEdgeInterior v i q)
    (hp : OnEdgeInterior v j p) (hr : OnEdgeInterior v l r)
    (nj : j ≠ i) (nl : l ≠ i) :
    let d := v (i+1) - v i
    let u := ‖q-p‖⁻¹ • (q-p)
    let w := ‖r-q‖⁻¹ • (r-q)
    ⟪u,d⟫ = ⟪w,d⟫ ↔ w = reflectAcross d u := by
  intro d u w
  have a := sub_ne_zero.mpr (separate hn hv hq hp nj).symm
  have b := sub_ne_zero.mpr (separate hn hv hq hr nl)
  apply law d u w _ ((unit_speed a).trans (unit_speed b).symm)
  obtain ⟨c,h⟩ := half hn hv hq
  have hu : c * cross d u < 0 := by
    have G := mul_pos (inv_pos.mpr (norm_pos_iff.mpr a)) (h j nj p hp)
    change 0 < _ * (c * cross d (p-q)) at G
    simp [u,cross] at G ⊢
    linarith
  have hw : 0 < c * cross d w := by
    have G := mul_pos (inv_pos.mpr (norm_pos_iff.mpr b)) (h l nl r hr)
    change 0 < _ * (c * cross d (r-q)) at G
    simp [w,cross] at G ⊢
    linarith
  by_contra! non
  have e := mul_nonneg (sq_nonneg c) non
  linarith [mul_neg_of_neg_of_pos hu hw]

variable [NeZero k]

theorem length_deriv (x y : Pl) (h : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • y‖) ⟪‖x‖⁻¹ • x,y⟫ 0 := by
  have H : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hx := norm_ne_zero_iff.mpr h
  have D := H.norm_sq.sqrt (by simp [hx])
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero] at D
  rw [real_inner_smul_left,show ‖x‖⁻¹ * ⟪x,y⟫ = 2 * ⟪x,y⟫ / (2 * ‖x‖) by field_simp]
  exact D

/-- Discrete integration by parts on a cycle. -/
theorem flux (U D : ZMod k → Pl) (b : ZMod k → ℝ) :
    (∑ j, ⟪U j,b (j+1) • D (j+1) - b j • D j⟫) =
      ∑ j, b (j+1) * (⟪U j,D (j+1)⟫ - ⟪U (j+1),D (j+1)⟫) := by
  simp only [inner_sub_right,real_inner_smul_right,mul_sub,sum_sub_distrib]
  exact congrArg (_ - ·) (Equiv.sum_comp (Equiv.addRight (1 : ZMod k))
    (fun j => b j * ⟪U j,D j⟫)).symm

/-- On a product of lines every stationary non-collapsed chain is
globally minimal. Conversely unrestricted minimizers are stationary. -/
theorem stationary (X D : ZMod k → Pl) (t : ZMod k → ℝ) :
    let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
    let E := fun s j => P s (j+1) - P s j
    let U := fun j => ‖E t j‖⁻¹ • E t j
    (∀ j, E t j ≠ 0) →
    ((∀ s, (∑ j, ‖E t j‖) ≤ ∑ j, ‖E s j‖) ↔
      ∀ j, ⟪U j,D (j+1)⟫ = ⟪U (j+1),D (j+1)⟫) := by
  intro P E U ne
  let V := fun (b : ZMod k → ℝ) (j : ZMod k) => b (j+1) • D (j+1) - b j • D j
  have affine (b : ZMod k → ℝ) (r : ℝ) (j) :
      E (t + r • b) j = E t j + r • V b j := by
    simp only [E,P,V,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,
      mul_smul,smul_sub]
    abel
  constructor
  · intro best i
    let b : ZMod k → ℝ := fun j => if j = i+1 then 1 else 0
    let f := fun r : ℝ => ∑ j, ‖E t j + r • V b j‖
    have m : IsLocalMin f 0 := by
      apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
      intro r _
      change f 0 ≤ f r
      simpa only [f,zero_smul,add_zero,affine] using best (t + r • b)
    have df : HasDerivAt f (∑ j, ⟪U j,V b j⟫) 0 :=
      HasDerivAt.fun_sum (A := fun j r => ‖E t j + r • V b j‖)
        (fun j _ => length_deriv _ _ (ne j))
    have h := m.hasDerivAt_eq_zero df
    change (∑ j, ⟪U j,b (j+1) • D (j+1) - b j • D j⟫) = 0 at h
    rw [flux] at h
    simpa [b,ite_mul,sub_eq_zero] using h
  · intro tan s
    let b : ZMod k → ℝ := s - t
    have zero : (∑ j, ⟪U j,V b j⟫) = 0 := by
      unfold V
      rw [flux]
      simp [tan]
    calc
      _ = ∑ j, (‖E t j‖ + ⟪U j,V b j⟫) := by rw [sum_add_distrib,zero,add_zero]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        have self : ⟪U j,E t j⟫ = ‖E t j‖ := by
          simp only [U,real_inner_smul_left,real_inner_self_eq_norm_sq]
          have nz := norm_ne_zero_iff.mpr (ne j)
          field_simp
        have line : E s j = E t j + V b j := by
          simpa [b,add_comm t] using affine b 1 j
        rw [← self,← inner_add_right,← line]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (by rw [show ‖U j‖ = 1 from unit_speed (ne j),one_mul]))

/-- The set of minimizers can touch the endpoints. It suffices to
escape each face of the parameter cube individually. -/
theorem combine (X D : ZMod k → Pl) :
    let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
    let L := fun s => ∑ j, ‖P s (j+1) - P s j‖
    let good := fun t => (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, L t ≤ L s
    (∀ i, (∃ t, good t ∧ 0 < t i) ∧ (∃ t, good t ∧ t i < 1)) →
    ∃ t, (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ s, L t ≤ L s := by
  intro P L good witnesses
  let mid := fun (a b : ZMod k → ℝ) j => (a j + b j)/2
  have mix (a b) (ha : good a) (hb : good b) : good (mid a b) := by
    constructor
    · intro j
      obtain ⟨u,v⟩ := ha.1 j
      obtain ⟨r,s⟩ := hb.1 j
      unfold mid
      constructor <;> linarith
    have cv : L (mid a b) ≤ (1/2 : ℝ) * (L a + L b) := by
      unfold L
      rw [← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro j _
      have e : P (mid a b) (j+1) - P (mid a b) j = (1/2 : ℝ) •
          ((P a (j+1)-P a j) + (P b (j+1)-P b j)) := by
        simp only [P,mid]
        module
      rw [e,norm_smul_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    intro s
    linarith [ha.2 s,hb.2 s]
  have step (I : Finset (ZMod k)) :
      ∃ t, good t ∧ ∀ j ∈ I, t j ∈ Set.Ioo (0 : ℝ) 1 := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨t,h,_⟩ := (witnesses 0).1
      exact ⟨t,h,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨a,ha,lo⟩ := (witnesses i).1
      obtain ⟨b,hb,hi⟩ := (witnesses i).2
      obtain ⟨t,ht,ok⟩ := ih
      have m := mix a b ha hb
      refine ⟨_,mix t _ ht m,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · obtain ⟨tl,th⟩ := ht.1 j
        obtain ⟨al,ah⟩ := ha.1 j
        obtain ⟨bl,bh⟩ := hb.1 j
        unfold mid
        constructor <;> linarith
      obtain ⟨tl,th⟩ := ok j h
      obtain ⟨ml,mh⟩ := m.1 j
      change (t j + mid a b j)/2 ∈ Set.Ioo (0 : ℝ) 1
      constructor <;> linarith
  obtain ⟨t,h,ok⟩ := step univ
  exact ⟨t,fun j => ok j (mem_univ j),h.2⟩

/-- Passing to cyclic indices preserves the wrap-around collision, even
at period two. The input orbit need not have least period k. -/
theorem cyclic (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v) (hk : 2 ≤ k) :
    (∃ q, IsPeriodicBilliardTrajectory v k q) ↔
    ∃ (a : ZMod k → ZMod n) (p : ZMod k → Pl),
      (∀ j, a (j+1) ≠ a j) ∧ (∀ j, OnEdgeInterior v (a j) (p j)) ∧
      ∀ j, let u := p (j+1) - p j
           let w := p (j+1+1) - p (j+1)
           let d := v (a (j+1)+1) - v (a (j+1))
           ‖w‖⁻¹ • w = reflectAcross d (‖u‖⁻¹ • u) := by
  constructor
  · rintro ⟨q,h⟩
    let p : ZMod k → Pl := fun j => q j.val
    have rep (j : ℕ) : p j = q j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases lt : j < k
        · simp [p,ZMod.val_natCast,Nat.mod_eq_of_lt lt]
        have sub := ih (j-k) (by omega)
        have e : ((j-k : ℕ) : ZMod k) = (j : ZMod k) := by
          rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero]
        rw [← e,sub,← h.periodic (j-k),Nat.sub_add_cancel (by omega)]
    have back (j : ZMod k) : q (j.val+1) = p (j+1) := by rw [← rep,Nat.cast_add,
      Nat.cast_one,ZMod.natCast_zmod_val]
    have back' (j : ZMod k) : q (j.val+2) = p (j+1+1) := by
      rw [← rep,Nat.cast_add,Nat.cast_ofNat,add_assoc,one_add_one_eq_two,ZMod.natCast_zmod_val]
    choose a ha using fun j : ZMod k => h.bounce j.val
    refine ⟨a,p,?_,ha,?_⟩
    · intro j eq
      apply h.noSameEdge j.val (a j) (ha j)
      rw [back,← eq]
      exact ha _
    · intro j
      have g := h.reflection j.val (a (j+1)) (by rw [back]; exact ha _)
      rw [back,back'] at g
      exact g
  · rintro ⟨a,p,diff,edge,law⟩
    have unique (j) (i) (h : OnEdgeInterior v i (p j)) : i = a j := by
      by_contra ne
      exact separate hn hv (edge j) h ne rfl
    refine ⟨fun j : ℕ => p (j : ZMod k),hk,?_,?_,?_,?_⟩
    · intro j
      simp
    · exact fun j => ⟨_,edge _⟩
    · intro j i hi hj
      simp only [Nat.cast_add,Nat.cast_one] at hj
      exact diff j ((unique _ i hj).symm.trans (unique _ i hi))
    · intro j i hi
      simp only [Nat.cast_add,Nat.cast_one] at hi
      rw [unique _ i hi]
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two]
        using law (j : ZMod k)

theorem fixed_word (law : H1) (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v)
    (a : ZMod k → ZMod n) (diff : ∀ j, a (j+1) ≠ a j)
    (t : ZMod k → ℝ) (int : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) :
    let X := fun j => v (a j)
    let D := fun j => v (a j + 1) - X j
    let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
    let E := fun s j => P s (j+1) - P s j
    (∀ s, (∑ j, ‖E t j‖) ≤ ∑ j, ‖E s j‖) ↔
    ∀ j, ‖E t (j+1)‖⁻¹ • E t (j+1) = reflectAcross (D (j+1)) (‖E t j‖⁻¹ • E t j) := by
  intro X D P E
  have edge (j) : OnEdgeInterior v (a j) (P t j) := ⟨_,(int j).1,(int j).2,rfl⟩
  have ne (j) : E t j ≠ 0 :=
    sub_ne_zero.mpr (separate hn hv (edge j) (edge (j+1)) (diff j))
  refine (stationary X D t ne).trans (forall_congr' (fun j => ?_))
  exact bounce_iff law hn hv (edge (j+1)) (edge j) (edge (j+1+1)) (diff j).symm (diff (j+1))

/-- Exact test at each prescribed period. No least-period assumption,
no uniqueness or isolation of the minimizing tuple. -/
theorem variational (law : H1) (hn : 3 ≤ n) (hv : IsConvexPolygonVertices v) (hk : 2 ≤ k) :
    (∃ q, IsPeriodicBilliardTrajectory v k q) ↔
    ∃ a : ZMod k → ZMod n, (∀ j, a (j+1) ≠ a j) ∧
      let X := fun j => v (a j)
      let D := fun j => v (a j + 1) - X j
      let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
      let L := fun s => ∑ j, ‖P s (j+1) - P s j‖
      let good := fun t => (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, L t ≤ L s
      ∀ i, (∃ t, good t ∧ 0 < t i) ∧ (∃ t, good t ∧ t i < 1) := by
  rw [cyclic hn hv hk]
  constructor
  · rintro ⟨a,p,diff,edge,reflect⟩
    unfold OnEdgeInterior at edge
    choose t ht hu eq using edge
    have int (j) : t j ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht j,hu j⟩
    have best := (fixed_word law hn hv a diff t int).mpr (by
      intro j
      have r := reflect j
      simp only [eq] at r
      exact r)
    refine ⟨a,diff,fun i => ?_⟩
    have box (j) := Set.Ioo_subset_Icc_self (int j)
    exact ⟨⟨t,⟨box,best⟩,ht i⟩,⟨t,⟨box,best⟩,hu i⟩⟩
  · rintro ⟨a,diff,test⟩
    let X := fun j => v (a j)
    let D := fun j => v (a j + 1) - X j
    obtain ⟨t,int,best⟩ := combine X D test
    exact ⟨a,fun j => X j + t j • D j,diff,
      fun j => ⟨t j,(int j).1,(int j).2,rfl⟩,(fixed_word law hn hv a diff t int).mp best⟩

/-- The remaining implication is a question about faces of boxes
and unrestricted minima of finite sums of Euclidean distances. -/
def H2 : Prop :=
  let test := fun n : ℕ => ∀ v : ZMod n → Pl, IsConvexPolygonVertices v →
      ∃ k : ℕ, ∃ _ : NeZero k, 2 ≤ k ∧
      ∃ a : ZMod k → ZMod n, (∀ j, a (j+1) ≠ a j) ∧
        let X := fun j => v (a j)
        let D := fun j => v (a j + 1) - X j
        let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
        let L := fun s => ∑ j, ‖P s (j+1) - P s j‖
        let good := fun t => (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, L t ≤ L s
        ∀ i, (∃ t, good t ∧ 0 < t i) ∧ (∃ t, good t ∧ t i < 1)
  ∀ n, 3 ≤ n → test (n+1) → test n

theorem criterion (law : H1) :
    let test := fun n : ℕ => ∀ v : ZMod n → Pl, IsConvexPolygonVertices v →
      ∃ k : ℕ, ∃ _ : NeZero k, 2 ≤ k ∧
      ∃ a : ZMod k → ZMod n, (∀ j, a (j+1) ≠ a j) ∧
        let X := fun j => v (a j)
        let D := fun j => v (a j + 1) - X j
        let P := fun (s : ZMod k → ℝ) j => X j + s j • D j
        let L := fun s => ∑ j, ‖P s (j+1) - P s j‖
        let good := fun t => (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, L t ≤ L s
        ∀ i, (∃ t, good t ∧ 0 < t i) ∧ (∃ t, good t ∧ t i < 1)
    ∀ n, 3 ≤ n → (NGonalBilliardsConjecture n ↔ test n) := by
  intro test n hn
  constructor
  · intro h v hv
    obtain ⟨k,q,hq⟩ := h v hv
    have hk := hq.hm
    let nz : NeZero k := ⟨by omega⟩
    exact ⟨k,nz,hk,(variational law hn hv hk).mp ⟨q,hq⟩⟩
  · intro h v hv
    obtain ⟨k,nz,hk,w⟩ := h v hv
    exact ⟨k,(variational law hn hv hk).mpr w⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_118393.main := by
  intro law step n m hn lt assumeM
  have down (j) (hj : 3 ≤ j) (h : NGonalBilliardsConjecture (j+1)) :
      NGonalBilliardsConjecture j :=
    (criterion law j hj).mpr (step j hj ((criterion law (j+1) (by omega)).mp h))
  suffices ∀ b, n ≤ b → NGonalBilliardsConjecture b → NGonalBilliardsConjecture n from
    this m lt.le assumeM
  intro b le
  induction le with
  | refl => exact id
  | @step j le ih => exact fun h => ih (down j (hn.trans le) h)

theorem exact_split : (∀ n m : ℕ, 3 ≤ n → n < m →
    NGonalBilliardsConjecture m → NGonalBilliardsConjecture n) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨specular,?_⟩,fun h => main h.1 h.2⟩
  intro n hn next
  exact (criterion specular n hn).mp (h n (n+1) hn (by omega)
    ((criterion specular (n+1) (by omega)).mpr next))

end OMA.R_mo_118393_R2
