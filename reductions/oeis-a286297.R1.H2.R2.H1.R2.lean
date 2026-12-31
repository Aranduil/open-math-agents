import OMAReductions.R_oeis_a286297_R1_H2_R2

-- Reduction oeis-a286297.R1.H2.R2.H1.R2
-- Credit: @Magicalliuning
-- Liuning Peng with OpenAI Codex (GPT-6), Apache-2.0.

/-!
# Two alternating sums for every column and every gap

Read strict negative marks on the input, row and opposite projections.
The unknown column translates the row by c, the opposite label by 2c.
Taking alternating sums retains just the parity of c. Thus two
integer tests cover every signed column, including zero. Each test
is open. They use no candidate column, spacing, inverse sequence or
upper bound on individual delays.

Besides the exact target for the two-omission bundle, the same tests
imply full surjectivity. The quantitative certificate uses the resource
inequality of LRC07 in the merged parent. The calculation with alternating
weights is separate from the earlier parity balance of periodic classes.
-/
namespace OMA.R_oeis_a286297_R1_H2_R2_H1_R2
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2
open OMA.R_oeis_a286297_R1_H2_R2.Diag
open scoped Classical

private def chi (i : ℕ) : ℤ := (-1:ℤ)^i
private def alt (f : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ range n, chi i * (f i:ℤ)

private lemma sign (i : ℕ) : chi i = 1 ∨ chi i = -1 := by
  induction i with
  | zero => simp [chi]
  | succ i ih =>
    have eq : chi (i+1) = chi i * (-1) := pow_succ _ _
    rw [eq]
    omega

private lemma chi_add (i j : ℕ) : chi (i+j)=chi i*chi j := pow_add _ _ _

private lemma sum_bound (S : Finset ℕ) (h : ℕ → ℤ) (K : ℤ)
    (b : ∀ i ∈ S, |h i| ≤ K) :
    |∑ i ∈ S, h i| ≤ (S.card:ℤ)*K := by
  have z := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at z
  exact (abs_sum_le_sum_abs _ _).trans z

private lemma amount (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n k : ℕ) :
    |alt f (n+k) - alt f n| ≤ (k:ℤ) := by
  unfold alt
  rw [sum_range_add,add_sub_cancel_left]
  have b := sum_bound (range k) (fun i => chi (n+i)*(f (n+i):ℤ)) 1 (by
    intro i _
    have h := hf (n+i)
    rcases sign (n+i) with p|p <;> rw [p] <;> rw [abs_le] <;> omega)
  simpa using b

private lemma translate (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (n k : ℕ) :
    |alt f n - chi k*alt (fun i => f (i+k)) n| ≤ 2*(k:ℤ) := by
  have eq : alt f (n+k)=alt f k+chi k*alt (fun i => f (i+k)) n := by
    rw [Nat.add_comm n k]
    unfold alt
    rw [sum_range_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [chi_add,Nat.add_comm k i,mul_assoc]
  have b := amount f hf n k
  have a := amount f hf 0 k
  rw [zero_add,show alt f 0=0 by simp [alt],sub_zero,abs_le] at a
  rw [abs_le] at b ⊢
  omega

private lemma mismatch (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (S : Finset ℕ) (eq : ∀ i, i ∉ S → f i=g i) (n : ℕ) :
    |alt f n - alt g n| ≤ (S.card:ℤ) := by
  let D (i : ℕ) := chi i * (f i:ℤ) - chi i * (g i:ℤ)
  have h : (∑ i ∈ range n ∩ S, D i) = alt f n - alt g n := by
    rw [alt,alt,← sum_sub_distrib]
    refine sum_subset inter_subset_left ?_
    intro i hi hn
    have e := eq i (fun h => hn (mem_inter.mpr ⟨hi,h⟩))
    dsimp only [D]
    rw [e,sub_self]
  have b := sum_bound (range n ∩ S) D 1 (by
    intro i _
    dsimp only [D]
    have := hf i
    have := hg i
    rcases sign i with p|p <;> rw [p,abs_le] <;> omega)
  rw [h,mul_one] at b
  exact b.trans (by exact_mod_cast card_le_card (show range n ∩ S ⊆ S from inter_subset_right))

private lemma move (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (a b : ℕ) (S : Finset ℕ) (eq : ∀ i, i ∉ S → f (i+a)=g (i+b)) (n : ℕ) :
    |alt f n - chi (a+b)*alt g n| ≤ 2*(a:ℤ)+2*b+S.card := by
  have e := mismatch (fun i => f (i+a)) (fun i => g (i+b))
    (fun i => hf _) (fun i => hg _) S eq n
  have p := translate f hf n a
  have q := translate g hg n b
  rw [chi_add]
  rcases sign a with ha|ha <;> rcases sign b with hb|hb <;>
    rw [ha,hb] <;> rw [ha] at p <;> rw [hb] at q <;>
    rw [abs_le] at e p q ⊢ <;> omega

private def inp (r : ℕ → ℕ) (J C x : ℕ) := if x+J < r x+C then 1 else (0:ℕ)
private noncomputable def row (r : ℕ → ℕ) (J C x : ℕ) :=
  if ∃ i, i+J < r i+C ∧ r i+C=x+J then 1 else (0:ℕ)
private noncomputable def outp (r : ℕ → ℕ) (J C x : ℕ) :=
  if ∃ i, i+J < r i+C ∧ 2*(r i+C)=x+2*J+i then 1 else (0:ℕ)

private lemma ib (r : ℕ → ℕ) (J C i : ℕ) : inp r J C i ≤ 1 := by unfold inp;split <;> omega
private lemma rb (r : ℕ → ℕ) (J C i : ℕ) : row r J C i ≤ 1 := by unfold row;split <;> omega
private lemma ob (r : ℕ → ℕ) (J C i : ℕ) : outp r J C i ≤ 1 := by unfold outp;split <;> omega

private noncomputable def errorAt (r : ℕ → ℕ) (J C n : ℕ) :=
  alt (inp r J C) n - alt (row r J C) n - alt (outp r J C) n

private noncomputable def test (r : ℕ → ℕ) (w : ℤ) (n : ℕ) :=
  alt (inp r 0 0) n - alt (outp r 0 0) n - w * alt (row r 0 0) n

variable {v : ℕ} {r : ℕ → ℕ}

private lemma band (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ C+J ∧ ∀ i, i ∉ S → (i+J < r i+C ↔ i < r i) := by
  obtain ⟨H,h⟩ := narrow_band_Y r hr J 0 (C+J)
  let S := (range (2*H+1)).filter (fun i => r i ≤ i+J ∧ i < r i+C)
  let f (i : ℕ) := i+J-r i
  have cond (i : ℕ) (hi : i ∈ S) : r i ≤ i+J ∧ i < r i+C := (mem_filter.mp hi).2
  have sub : S.image f ⊆ range (C+J) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have := cond i hi
    exact mem_range.mpr (by dsimp [f];omega)
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj e
    have := cond i hi
    have := cond j hj
    exact projection_inj_Y r hr i j (Or.inl (by dsimp [f] at e;omega))
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at b
  refine ⟨S,b,fun i hi => ?_⟩
  by_cases q : r i ≤ i+J ∧ i < r i+C
  · have := h i (by omega) (by omega)
    have := (hr i).1
    exact (hi (mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩)).elim
  omega

private lemma compare (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C n : ℕ) :
    |test r (chi (C+J)) n - errorAt r J C n| ≤ 9*((C:ℤ)+J) := by
  obtain ⟨S,hS,b⟩ := band hr J C
  let A := S.image (fun i => r i-J)
  let B := S.image (fun i => 2*r i-i-2*J)
  have a : A.card ≤ S.card := card_image_le
  have e : B.card ≤ S.card := card_image_le
  have f (t : ℕ) (nt : t ∉ A) : row r J C (t+C)=row r 0 0 (t+J) := by
    have eq (i : ℕ) (hi : r i=t+J) : i+J < r i+C ↔ i < r i := by
      apply b
      intro m
      exact nt (mem_image.mpr ⟨i,m,by omega⟩)
    simp only [row,add_zero]
    apply if_congr _ rfl rfl
    constructor <;> rintro ⟨i,h₁,h₂⟩
    · exact ⟨i,(eq i (by omega)).mp h₁,by omega⟩
    exact ⟨i,(eq i h₂).mpr h₁,by omega⟩
  have g (t : ℕ) (nt : t ∉ B) : outp r J C (t+2*C)=outp r 0 0 (t+2*J) := by
    have eq (i : ℕ) (hi : 2*r i=t+2*J+i) : i+J < r i+C ↔ i < r i := by
      apply b
      intro m
      exact nt (mem_image.mpr ⟨i,m,by omega⟩)
    simp only [outp,mul_zero,add_zero]
    apply if_congr _ rfl rfl
    constructor <;> rintro ⟨i,h₁,h₂⟩
    · exact ⟨i,(eq i (by omega)).mp h₁,by omega⟩
    exact ⟨i,(eq i h₂).mpr h₁,by omega⟩
  have u := mismatch _ _ (ib r J C) (ib r 0 0) S (by
    intro i hi
    simp only [inp,add_zero,b i hi]) n
  have m := move _ _ (rb r J C) (rb r 0 0) C J A f n
  have y := move _ _ (ob r J C) (ob r 0 0) (2*C) (2*J) B g n
  have hχ : chi (2*C+2*J)=1 := by
    rw [show 2*C+2*J=C+J+(C+J) by omega,chi_add]
    rcases sign (C+J) with q|q <;> rw [q] <;> norm_num
  rw [hχ,one_mul] at y
  unfold test errorAt
  rw [abs_le] at u m y ⊢
  omega

private lemma tail_bound (r : ℕ → ℕ) (J C H : ℕ)
    (he : ∀ i ≥ H, inp r J C i=row r J C i+outp r J C i) (n : ℕ) :
    |errorAt r J C n| ≤ 2*(H:ℤ) := by
  let D (i : ℕ) := chi i * (inp r J C i:ℤ) - chi i * (row r J C i:ℤ) -
      chi i * (outp r J C i:ℤ)
  have e : (∑ i ∈ range n ∩ range H, D i)=errorAt r J C n := by
    unfold errorAt alt
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_subset inter_subset_left
    intro i hi no
    have b := he i (le_of_not_gt (fun l => no (mem_inter.mpr ⟨hi,mem_range.mpr l⟩)))
    dsimp only [D]
    rw [b,Nat.cast_add,mul_add]
    ring
  have u := sum_bound (range n ∩ range H) D 2 (by
    intro i _
    have := ib r J C i
    have := rb r J C i
    have := ob r J C i
    dsimp only [D]
    rcases sign i with p|p <;> rw [p,abs_le] <;> omega)
  have h := card_le_card (show range n ∩ range H ⊆ range H from inter_subset_right)
  rw [card_range] at h
  rw [e] at u
  omega

private lemma exceptions (v J C : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 2*C+v ∧ ∀ x, x ∉ E →
      2*C ≤ x ∧ v ≤ a ((x+J-C)*(x+J-C)+x) := by
  obtain ⟨H,h⟩ := tail_cells_Y J C v
  let f (x : ℕ) := a ((x+J-C)*(x+J-C)+x)
  let S := (range H).filter fun x => 2*C ≤ x ∧ f x < v
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy e
    have l : 2*C ≤ x := (mem_filter.mp hx).2.1
    have k : 2*C ≤ y := (mem_filter.mp hy).2.1
    by_contra ne
    apply distinct_on_conflict (by omega : x ≤ 2*(x+J-C))
      (by omega : y ≤ 2*(y+J-C)) (by omega) _ e
    right;left;dsimp;omega
  have sub : S.image f ⊆ range v := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (mem_filter.mp hi).2.2
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at b
  refine ⟨range (2*C) ∪ S,(card_union_le _ _).trans (by rw [card_range];omega),?_⟩
  intro x hx
  have l : 2*C ≤ x := le_of_not_gt (fun u => hx (mem_union_left _ (mem_range.mpr u)))
  by_cases he : H ≤ x
  · exact h x he
  exact ⟨l,le_of_not_gt (fun u => hx (mem_union_right _
    (mem_filter.mpr ⟨mem_range.mpr (by omega),l,u⟩)))⟩

private lemma budget (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C : ℕ) (miss : ∀ x, r x+C ≠ x+J) (n : ℕ) :
    |errorAt r J C n|+2 ≤ 3*(2*(C:ℤ)+v) := by
  obtain ⟨E,ce,he⟩ := exceptions v J C
  let T := (range n).filter (fun i => inp r J C i < row r J C i+outp r J C i)
  have cov (i : ℕ) : inp r J C i ≤ row r J C i+outp r J C i+(if i ∈ E then 1 else 0) :=
    cover_Y r hr J C miss E he i
  have ct : T.card < E.card := by
    have hh := (resources_Y r hr J C miss ∅ E T (notMem_empty _) (by simp) (by
      intro i
      change inp r J C i+(if i ∈ T then 1 else 0) ≤
        row r J C i+outp r J C i+(if i ∈ E then 1 else 0)
      by_cases m : i ∈ T
      · have e : inp r J C i < row r J C i+outp r J C i := (mem_filter.mp m).2
        rw [if_pos m];omega
      rw [if_neg m,add_zero];exact cov i)).1
    simpa using hh
  let D (i : ℕ) := chi i * (inp r J C i:ℤ) - chi i * (row r J C i:ℤ) -
      chi i * (outp r J C i:ℤ)
  have bd (i : ℕ) (hi : i ∈ range n) : |D i| ≤
      (if i ∈ E then (1:ℤ) else 0)+2*(if i ∈ T then (1:ℤ) else 0) := by
    have b : i ∈ T ↔ inp r J C i < row r J C i+outp r J C i :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
    have k := cov i
    have := rb r J C i
    have := ob r J C i
    dsimp only [D]
    rw [abs_le,if_congr b rfl rfl]
    rcases sign i with p|p <;> rw [p] <;> split_ifs at k ⊢ <;> omega
  have count (S : Finset ℕ) :
      (∑ i ∈ range n, (if i ∈ S then (1:ℤ) else 0)) ≤ S.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show (range n).filter (fun i => i ∈ S) ⊆ S from
      fun _ h => (mem_filter.mp h).2)
  have b := (abs_sum_le_sum_abs D (range n)).trans (sum_le_sum bd)
  rw [sum_add_distrib,← mul_sum] at b
  have e : (∑ i ∈ range n, D i)=errorAt r J C n := by
    unfold D errorAt alt
    rw [sum_sub_distrib,sum_sub_distrib]
  rw [e] at b
  have := count E
  have := count T
  omega

/-- A finite cutoff gives a simultaneous certificate for all columns in
a range. The sign of the row contribution depends only on parity. -/
theorem omission_bound (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) (n : ℕ) :
    |test r (chi c.natAbs) n| + 2 ≤ 3*(v:ℤ)+9*c.natAbs+6*c.toNat := by
  let C := c.toNat
  let J := (-c).toNat
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro h
    exact mc (occurs_at_Y r hr c x (by dsimp [C,J] at h;omega))
  have h := compare hr J C n
  have b := budget hr J C miss n
  rw [show C+J=c.natAbs by dsimp [C,J];omega] at h
  rw [abs_le] at h
  have e := abs_le.mp (show |errorAt r J C n| ≤ 3*(2*(C:ℤ)+v)-2 by omega)
  apply le_of_sub_nonpos
  have f : |test r (chi c.natAbs) n| ≤ 3*(v:ℤ)+9*c.natAbs+6*c.toNat-2 := by
    rw [abs_le]
    dsimp [C] at *
    omega
  omega

private lemma row_finite (r : ℕ → ℕ) (t : ℕ) :
    row r 0 0 t = if ∃ i < t, i < r i ∧ r i=t then 1 else 0 := by
  simp only [row,add_zero]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i,e,h⟩;exact ⟨i,by omega,e,h⟩
  rintro ⟨i,_,e,h⟩;exact ⟨i,e,h⟩

private lemma out_finite (r : ℕ → ℕ) (t : ℕ) :
    outp r 0 0 t = if ∃ i < t, i < r i ∧ 2*r i=t+i then 1 else 0 := by
  simp only [outp,add_zero,mul_zero]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨i,e,h⟩;exact ⟨i,by omega,e,h⟩
  rintro ⟨i,_,e,h⟩;exact ⟨i,e,h⟩

/-- All three signs at t are known by the time ray t is inspected. -/
theorem prefix_identity (r : ℕ → ℕ) (w : ℤ) (n : ℕ) :
    test r w n =
      ∑ t ∈ range n, (-1:ℤ)^t * (
        (if t < r t then (1:ℤ) else 0) -
        (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0) -
        w*(if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0)) := by
  unfold test alt
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  simp only [chi,inp,add_zero,row_finite,out_finite,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

/-- The cutoff n certifies coverage. The actual hit may occur later. -/
theorem finite_certificate (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (n : ℕ)
    (large : 3*(v:ℤ)+9*c.natAbs+6*c.toNat <
      |∑ t ∈ range n, (-1:ℤ)^t * (
        (if t < r t then (1:ℤ) else 0) -
        (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0) -
        (-1:ℤ)^c.natAbs*(if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0))| + 2) :
    ∃ j : ℕ, |c| ≤ j ∧ V j c=v := by
  by_contra h
  have b := omission_bound hr c h n
  rw [prefix_identity,chi] at b
  exact large.not_ge b

/-- Unbounded absolute discrepancy for the even-column sign. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
  ∀ B : ℤ, ∃ n : ℕ, B < |∑ t ∈ range n, (-1:ℤ)^t * (
    (if t < r t then (1:ℤ) else 0) -
    (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0) -
    (if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0))|

/-- Unbounded absolute discrepancy for the odd-column sign. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) →
  ∀ B : ℤ, ∃ n : ℕ, B < |∑ t ∈ range n, (-1:ℤ)^t * (
    (if t < r t then (1:ℤ) else 0) -
    (if ∃ i < t, i < r i ∧ 2*r i=t+i then (1:ℤ) else 0) +
    (if ∃ i < t, i < r i ∧ r i=t then (1:ℤ) else 0))|

lemma both_signs (h₁ : H1) (h₂ : H2)
    (hv : 1 ≤ v) (ih : ∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t=w)
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (k : ℕ) (B : ℤ) :
    ∃ n, B < |test r (chi k) n| := by
  rcases sign k with p|p
  · obtain ⟨n,h⟩ := h₁ v hv ih r hr B
    refine ⟨n,?_⟩
    rw [p,prefix_identity]
    simpa only [one_mul] using h
  obtain ⟨n,h⟩ := h₂ v hv ih r hr B
  refine ⟨n,?_⟩
  rw [p,prefix_identity]
  simpa only [neg_one_mul,sub_neg_eq_add] using h

theorem surjectivity (h₁ : H1) (h₂ : H2) : OMA.R_oeis_a286297_R1.H2 := by
  have all (k : ℕ) : ∀ c : ℤ, ∃ n : ℕ, |c| ≤ n ∧ V n c=k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases z : k=0
      · subst k; exact all_zero_columns_Q
      choose r hr using fun i => actual_left_rays i k
      intro c
      by_contra miss
      obtain ⟨n,h⟩ := both_signs h₁ h₂ (show 1 ≤ k by omega) ih hr c.natAbs
        (3*(k:ℤ)+9*c.natAbs+6*c.toNat)
      have := omission_bound hr c miss n
      omega
  exact ⟨fun c v _ => all v c, fun d hd => (actual_right_diagonals blank_rows d hd).2.2,
    fun s hs => (actual_left_diagonals s hs).2.2⟩

/-- For the rigidity step it suffices that the cover identity holds
eventually. The two candidate columns need not be known to be omitted. -/
theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R2.H1 := by
  intro h₁ h₂ v hv ih c e _ _ _ r hr J C d U M Y F T bundle
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cover, _⟩ := bundle
  have exactness : ∀ i ≥ H, inp r J C i=row r J C i+outp r J C i := cover
  obtain ⟨n,h⟩ := both_signs h₁ h₂ hv ih hr (C+J) (9*((C:ℤ)+J)+2*H)
  have b := abs_le.mp (compare hr J C n)
  have g := abs_le.mp (tail_bound r J C H exactness n)
  have k : |test r (chi (C+J)) n| ≤ 9*((C:ℤ)+J)+2*H := by rw [abs_le];omega
  exact h.not_ge k
end OMA.R_oeis_a286297_R1_H2_R2_H1_R2
