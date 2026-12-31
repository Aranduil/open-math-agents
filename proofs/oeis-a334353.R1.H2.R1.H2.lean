import OMAReductions.R_oeis_a334353_R1_H2_R1

-- Credit: @yxchen-leo
-- Zhi-Wei Sun, https://oeis.org/A334353. Statement by @JeremyDevs.
-- Proves the sparse-complement block hypothesis of @dzako's
-- reductions/oeis-a334353.R1.H2.R1.lean (#334460).
-- The smooth shifted primes and finite characters in @wtho704's
-- notes 2401554 and 2403226 provided motivation. The proof here
-- needs no conjectural or external analytic inputs.

/-!
# Complete blocks of shifted primes for all exponents

1. For a family of vectors in a finite abelian group, keep a set S
   maximizing its size plus L times the log of its annihilator size.
   Every proper restriction now affects many vectors. To count
   characters with at most b nontrivial evaluations, restrict one
   vector at a time. Double counting finds a choice with small loss.
   A logarithmic potential pays for the loss each time the annihilator
   shrinks by a factor of at least two. The resulting bound makes the
   nontrivial Fourier mass of the Bernoulli subset sum smaller than
   the mass on the annihilator. This treats composite k as well.

2. On the dyadic interval with scale 2^i, discard p when p+1 has a
   prime factor larger than floor(2^(i+1)/(i+1)^6). Apply the finite
   result to the remaining vectors of valuations modulo k. Clearing
   exponents gives the required equality in natural numbers.

3. The discarded primes of the first kind have p+1=mq with q prime
   and m small. Bound such prime pairs by a centered sieve. The
   two exceptional classes modulo each prime l>M are 0 and 1/m.
   The local function is -1 there and 2/(l-2) elsewhere. Orthogonality
   over complete periods diagonalizes its squarefree tensor products.
   The incomplete-period error costs at most D^4 for moduli up to D.
   An elementary log-weighted truncation and harmonic sum estimates
   control the diagonal. Finally take M=(1+log₂ X)^6, Y=2^floor(log₂ X/128)
   and D=Y^8, with integer binary logarithms.

The result is the full H2 of this reduction. The unrestricted relation
required by H3 is separate.
-/

namespace PrimeBlocks

open Finset Real

variable {ι G : Type*} [AddCommGroup G] [Fintype G]
variable (v : ι → G)

/-- Characters vanishing on the indicated vectors (multiplicative notation). -/
noncomputable def ann (T : Finset ι) : Finset (AddChar G ℂ) := by
  classical
  exact univ.filter fun χ => ∀ i ∈ T, χ (v i) = 1

theorem mem_ann {T : Finset ι} {χ : AddChar G ℂ} :
    χ ∈ ann v T ↔ ∀ i ∈ T, χ (v i) = 1 := by
  classical
  simp [ann]

theorem ann_pos (T : Finset ι) : 0 < (ann v T).card :=
  card_pos.mpr ⟨0,(mem_ann v).mpr fun i _ => by simp⟩

theorem ann_anti {T S : Finset ι} (h : T ⊆ S) : ann v S ⊆ ann v T :=
  fun _ hχ => (mem_ann v).mpr fun i hi => (mem_ann v).mp hχ i (h hi)

noncomputable def dim (T : Finset ι) : ℝ := log (ann v T).card

theorem dim_nonneg (T : Finset ι) : 0 ≤ dim v T :=
  log_nonneg (by exact_mod_cast ann_pos v T : (1 : ℝ) ≤ (ann v T).card)

theorem dim_anti {T S : Finset ι} (h : T ⊆ S) : dim v S ≤ dim v T :=
  log_le_log (by exact_mod_cast ann_pos v S)
    (by exact_mod_cast card_le_card (ann_anti v h))

theorem dim_upper (T : Finset ι) : dim v T ≤ log (Fintype.card G) := by
  have h := card_le_univ (ann v T)
  rw [AddChar.card_eq] at h
  exact log_le_log (by exact_mod_cast ann_pos v T) (by exact_mod_cast h)

/-- Indices of S whose characters need not vanish after imposing T. -/
noncomputable def active (S T : Finset ι) : Finset ι := by
  classical
  exact S.filter fun i => ∃ χ ∈ ann v T, χ (v i) ≠ 1

theorem mem_active {S T : Finset ι} {i : ι} :
    i ∈ active v S T ↔ i ∈ S ∧ ∃ χ ∈ ann v T, χ (v i) ≠ 1 := by
  classical
  exact mem_filter

theorem active_sub (S T : Finset ι) : active v S T ⊆ S :=
  fun _ h => ((mem_active v).mp h).1

theorem halve [DecidableEq ι] {S T : Finset ι} {i : ι} (hi : i ∈ active v S T) :
    2 * (ann v (insert i T)).card ≤ (ann v T).card := by
  classical
  obtain ⟨_,χ,hχ,hne⟩ := (mem_active v).mp hi
  let A := ann v (insert i T)
  let B := A.image (fun ψ => χ + ψ)
  have sub : A ⊆ ann v T := ann_anti v (subset_insert _ _)
  have sb : B ⊆ ann v T := by
    intro ψ hψ
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hψ
    refine (mem_ann v).mpr fun j hj => ?_
    rw [AddChar.add_apply, (mem_ann v).mp hχ j hj, (mem_ann v).mp (sub hφ) j hj, one_mul]
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro ψ hψ hp
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hp
    have h := (mem_ann v).mp hψ i (mem_insert_self _ _)
    rw [AddChar.add_apply,(mem_ann v).mp hφ i (mem_insert_self _ _),mul_one] at h
    exact hne h
  have eq : B.card = A.card :=
    card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have h := card_le_card (union_subset sub sb)
  rw [card_union_of_disjoint dis,eq,← two_mul] at h
  exact h

theorem drop [DecidableEq ι] {S T : Finset ι} {i : ι} (hi : i ∈ active v S T) :
    dim v (insert i T) + 1/2 ≤ dim v T := by
  have pos : 0 < ((ann v (insert i T)).card : ℝ) := by exact_mod_cast ann_pos v _
  have h := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) pos)
    (show (2:ℝ)*(ann v (insert i T)).card ≤ (ann v T).card by exact_mod_cast halve v hi)
  rw [log_mul (by norm_num) pos.ne'] at h
  unfold dim
  linarith [log_two_gt_d9]

/-- Every contraction of logarithmic index r is seen by at least L r vectors. -/
def Spread (S : Finset ι) (L : ℝ) : Prop :=
  ∀ T ⊆ S, L * (dim v T - dim v S) ≤ (active v S T).card

/-- Remove at most L log |G| vectors to guarantee the expansion condition. -/
theorem choose [DecidableEq ι] (A : Finset ι) {L : ℝ} (hL : 0 ≤ L) :
    ∃ S ⊆ A, Spread v S L ∧ ((A \ S).card : ℝ) ≤ L * log (Fintype.card G) := by
  classical
  obtain ⟨S,hS,best⟩ := A.powerset.exists_max_image
    (fun T => (T.card:ℝ) + L * dim v T) ⟨A,mem_powerset_self _⟩
  have sub := mem_powerset.mp hS
  refine ⟨S,sub,?_,?_⟩
  · intro T _
    let J := S \ active v S T
    have hj := best J (mem_powerset.mpr (sdiff_subset.trans sub))
    have hh : ann v T ⊆ ann v J := by
      intro χ hχ
      refine (mem_ann v).mpr fun i hi => ?_
      obtain ⟨his,ni⟩ := mem_sdiff.mp hi
      exact not_not.mp (fun h => ni ((mem_active v).mpr ⟨his,χ,hχ,h⟩))
    have dh : dim v T ≤ dim v J :=
      log_le_log (by exact_mod_cast ann_pos v T) (by exact_mod_cast card_le_card hh)
    have eq : (J.card:ℝ) + (active v S T).card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (active_sub v S T)
    linarith [mul_le_mul_of_nonneg_left dh hL]
  · have d := best A (mem_powerset_self _)
    have eq : ((A \ S).card:ℝ) + S.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith [mul_nonneg hL (dim_nonneg v A),
      mul_le_mul_of_nonneg_left (dim_upper v S) hL]

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

private theorem filter_sum {α : Type*} (d : Finset α) (f : α → Prop) [DecidablePred f] :
    (d.filter f).card = ∑ x ∈ d, if f x then (1 : ℕ) else 0 := by
  simp only [sum_boole, Nat.cast_id]

variable {ι G : Type*} [AddCommGroup G]
variable (v : ι → G)

noncomputable def wt (S : Finset ι) (χ : AddChar G ℂ) : ℕ := by
  classical
  exact (S.filter fun i => χ (v i) ≠ 1).card

theorem wt_le (S : Finset ι) (χ : AddChar G ℂ) : wt v S χ ≤ S.card := by
  classical
  exact card_filter_le _ _

variable [Fintype G]

noncomputable def light (S T : Finset ι) (b : ℕ) : Finset (AddChar G ℂ) :=
  (ann v T).filter fun χ => wt v S χ ≤ b

theorem mem_light {S T : Finset ι} {b : ℕ} {χ : AddChar G ℂ} :
    χ ∈ light v S T b ↔ χ ∈ ann v T ∧ wt v S χ ≤ b := mem_filter

theorem light_pos (S T : Finset ι) (b : ℕ) : 0 < (light v S T b).card := by
  classical
  exact card_pos.mpr ⟨0,(mem_light v).mpr ⟨(mem_ann v).mpr (by simp),by simp [wt]⟩⟩

theorem lower_weight [DecidableEq ι] {S : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (h : Spread v S L) {χ : AddChar G ℂ} (hχ : χ ∉ ann v S) :
    L / 2 ≤ wt v S χ := by
  classical
  let T := S.filter fun i => χ (v i) = 1
  have sub : T ⊆ S := filter_subset _ _
  have mem : χ ∈ ann v T := (mem_ann v).mpr fun _ hi => (mem_filter.mp hi).2
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ S, χ (v i) ≠ 1 := by
    by_contra! no
    exact hχ ((mem_ann v).mpr no)
  have hi' := (mem_active v (T := T)).mpr ⟨hi,χ,mem,ne⟩
  have dr := drop v hi'
  have le := dim_anti v (insert_subset hi sub)
  have sz : (active v S T).card ≤ wt v S χ := by
    apply card_le_card
    intro j hj
    obtain ⟨inS,ψ,hψ,hn⟩ := (mem_active v).mp hj
    exact mem_filter.mpr ⟨inS,fun eq => hn ((mem_ann v).mp hψ j
      (mem_filter.mpr ⟨inS,eq⟩))⟩
  have hmul := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ dim v T - dim v S by linarith) hL
  have sz' : ((active v S T).card : ℝ) ≤ wt v S χ := by exact_mod_cast sz
  linarith [h T sub]

/-- Counting nontrivial incidences in two ways gives one small cut. -/
theorem retain [DecidableEq ι] (S T : Finset ι) (b : ℕ)
    (h : 0 < (active v S T).card) :
    ∃ i ∈ active v S T,
      ((active v S T).card:ℝ) * ((light v S T b).card - ((light v S (insert i T) b).card:ℝ))
        ≤ (light v S T b).card * (b:ℝ) := by
  classical
  let A := active v S T
  let E := light v S T b
  let loss := fun i => (E.filter fun χ => χ (v i) ≠ 1).card
  have tot : ∑ i ∈ A, loss i ≤ E.card * b := by
    have eq : (∑ i ∈ A, loss i) =
        ∑ χ ∈ E, (A.filter fun i => χ (v i) ≠ 1).card := by
      simp only [loss,filter_sum]
      rw [sum_comm]
    rw [eq]
    calc
      _ ≤ ∑ _χ ∈ E, b := by
        refine sum_le_sum fun χ hχ => ?_
        have inc : (A.filter fun i => χ (v i) ≠ 1) ⊆ S.filter fun i => χ (v i) ≠ 1 :=
          filter_subset_filter _ (active_sub v S T)
        exact (card_le_card inc).trans ((mem_light v).mp hχ).2
      _ = _ := by simp
  obtain ⟨i,hi,small⟩ := A.exists_min_image loss (card_pos.mp h)
  have this : A.card * loss i ≤ E.card * b :=
    calc
      _ = ∑ _j ∈ A, loss i := by simp
      _ ≤ _ := (sum_le_sum small).trans tot
  have eq : light v S (insert i T) b = E.filter fun χ => χ (v i) = 1 := by
    ext χ
    simp [mem_light,mem_ann,E,and_comm,and_left_comm]
  have card : (light v S (insert i T) b).card + loss i = E.card := by
    rw [eq]
    exact card_filter_add_card_filter_not _
  have hc : ((light v S (insert i T) b).card:ℝ) + loss i = E.card := by exact_mod_cast card
  refine ⟨i,hi,?_⟩
  change (A.card:ℝ) * ((E.card:ℝ) - _) ≤ (E.card:ℝ) * b
  rw [show (E.card:ℝ) - (light v S (insert i T) b).card = loss i by linarith]
  exact_mod_cast this

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x-y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hy.le
  rwa [mul_sub y (x/y), mul_div_cancel₀ _ hy.ne', mul_one] at t

/-- Paying for a single restriction by the drop in the logarithmic potential. -/
private theorem pay {x y b n r s L : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hL : 0 < L)
    (hs : 0 ≤ s) (dr : s + 1/2 ≤ r)
    (big : 2*b < L*r) (sp : L*r ≤ n) (loss : n*(x-y) ≤ x*b) :
    L * (log x - log y) < 16*b*(log (1+r) - log (1+s)) := by
  have hr : 0 < r := by linarith
  have hn : 0 < n := by linarith
  have half : x ≤ 2*y := by
    nlinarith [mul_lt_mul_of_pos_right (big.trans_le sp) hx]
  have step : n * (log x - log y) ≤ 2*b := by
    apply le_of_mul_le_mul_left _ hy
    nlinarith only [mul_le_mul_of_nonneg_left (tangent hx hy) hn.le, loss,
      mul_le_mul_of_nonneg_right half hb.le]
  have step' : L*r * (log x - log y) ≤ 2*b := by
    rcases le_total (log x - log y) 0 with t|t
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans (by positivity)
    exact (mul_le_mul_of_nonneg_right sp t).trans step
  have lo : 0 ≤ log (1+r) - log (1+s) :=
    sub_nonneg.mpr (log_le_log (by positivity) (by linarith))
  have gain : 2 < 16*r*(log (1+r) - log (1+s)) := by
    nlinarith only [tangent (show 0 < 1+s by positivity) (show 0 < 1+r by positivity),
      mul_nonneg (show 0 ≤ 2*r-1 by linarith) lo,dr]
  apply lt_of_mul_lt_mul_left _ hr.le
  nlinarith only [step',mul_lt_mul_of_pos_left gain hb]

variable {ι G : Type*} [AddCommGroup G] [Fintype G]
variable (v : ι → G)

/-- Logarithmic bound on a ball for the weight induced by the chosen vectors. -/
theorem count_light [DecidableEq ι] {S : Finset ι} {L : ℝ} (hL : 0 < L)
    (h : Spread v S L) {b : ℕ} (hb : 0 < b) (T : Finset ι) (sub : T ⊆ S) :
    L * (log (light v S T b).card - dim v S) ≤
      b * (2 + 16 * log (1 + log (Fintype.card G))) := by
  classical
  let r := fun U => dim v U - dim v S
  let score := fun U => L * (log (light v S U b).card - dim v S) -
    16*b * log (1+r U)
  obtain ⟨U,hU,maxi⟩ := S.powerset.exists_max_image score ⟨S,mem_powerset_self _⟩
  have us := mem_powerset.mp hU
  have rn (V : Finset ι) (hv : V ⊆ S) : 0 ≤ r V := sub_nonneg.mpr (dim_anti v hv)
  have pos (V : Finset ι) : (0:ℝ) < (light v S V b).card := by
    exact_mod_cast light_pos v S V b
  have small : L * r U ≤ 2*b := by
    by_contra! big
    have sp : L * r U ≤ (active v S U).card := h U us
    have bpos : 0 < (b:ℝ) := by exact_mod_cast hb
    have npos : 0 < (active v S U).card := by
      exact_mod_cast (show (0:ℝ) < (active v S U).card by linarith)
    obtain ⟨i,hi,loss⟩ := retain v S U b npos
    have ssub := insert_subset ((mem_active v).mp hi).1 us
    have dec : r (insert i U) + 1/2 ≤ r U := by
      dsimp [r]
      linarith [drop v hi]
    have strict := pay (pos U) (pos _) bpos hL (rn _ ssub) dec big sp loss
    have cmp := maxi (insert i U) (mem_powerset.mpr ssub)
    dsimp only [score] at cmp
    linarith
  have t1 : log (light v S U b).card ≤ dim v U :=
    log_le_log (pos U) (by exact_mod_cast (card_filter_le (ann v U) (fun χ => wt v S χ ≤ b)))
  have t2 : 0 ≤ 16*(b:ℝ)*log (1+r U) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith [rn U us]))
  have t3 : log (1+r T) ≤ log (1+log (Fintype.card G)) := by
    apply log_le_log (by linarith [rn T sub])
    dsimp [r]
    linarith [dim_upper v T,dim_nonneg v S]
  have cmp := maxi T (mem_powerset.mpr sub)
  dsimp only [score] at cmp
  have st : L * (log (light v S U b).card - dim v S) ≤ 2*b :=
    (mul_le_mul_of_nonneg_left (sub_le_sub t1 le_rfl) hL.le).trans small
  linarith only [st,cmp,t2,mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ (16:ℝ)*b)]

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

variable {ι G : Type*} [AddCommGroup G] [Fintype G]
variable (v : ι → G)

/-- The total weight away from the annihilator is smaller than its size.
The estimate applies to every function with the displayed pointwise decay. -/
theorem mass_lt [DecidableEq ι] {S : Finset ι} {L c : ℝ} (hL : 0 < L)
    (hc : 0 < c) (h : Spread v S L)
    (budget : 2 * (2 + 16 * log (1 + log (Fintype.card G))) ≤ L*c)
    (slack : log ((S.card:ℝ) + 1) < c*L/4)
    (T : Finset (AddChar G ℂ)) (off : ∀ χ ∈ T, χ ∉ ann v S)
    (f : AddChar G ℂ → ℝ) (dec : ∀ χ ∈ T, f χ ≤ Real.exp (-c * wt v S χ)) :
    ∑ χ ∈ T, f χ < ((ann v S).card:ℝ) := by
  classical
  have pos : 0 < ((ann v S).card:ℝ) := by exact_mod_cast ann_pos v S
  have sub (b : ℕ) :
      (T.filter fun χ => wt v S χ = b) ⊆ light v S ∅ b := by
    intro χ hχ
    exact (mem_light v).mpr ⟨(mem_ann v).mpr (by simp),((mem_filter.mp hχ).2).le⟩
  have ball (b : ℕ) :
      ∑ χ ∈ T with wt v S χ = b, f χ ≤ (ann v S).card * Real.exp (-c*L/4) := by
    let E := T.filter fun χ => wt v S χ = b
    by_cases emp : E.Nonempty
    · obtain ⟨χ,hχ⟩ := emp
      have mem := mem_filter.mp hχ
      have lb := lower_weight v hL.le h (off _ mem.1)
      rw [mem.2] at lb
      have bp : (0:ℝ) < b := by linarith
      have bb := count_light v hL h (b := b) (by exact_mod_cast bp) ∅ (empty_subset _)
      have lt : log (light v S ∅ b).card + (-c*b) ≤ dim v S + (-c*L/4) := by
        apply le_of_mul_le_mul_left _ hL
        linarith only [bb,mul_le_mul_of_nonneg_left budget bp.le,
          mul_le_mul_of_nonneg_left lb (mul_nonneg hL.le hc.le)]
      calc
        _ ≤ ∑ _ ∈ E, Real.exp (-c*b) := by
          apply sum_le_sum
          intro ψ hψ
          have he := mem_filter.mp hψ
          exact (dec ψ he.1).trans (by rw [he.2])
        _ = E.card * Real.exp (-c*b) := by simp
        _ ≤ (light v S ∅ b).card * Real.exp (-c*b) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (sub b)) (Real.exp_pos _).le
        _ ≤ _ := by
          have e := Real.exp_le_exp.mpr lt
          have pl : (0:ℝ) < (light v S ∅ b).card := by exact_mod_cast light_pos v S ∅ b
          unfold dim at e
          rwa [Real.exp_add, Real.exp_add, Real.exp_log pl, Real.exp_log pos] at e
    · change ∑ χ ∈ E, f χ ≤ _
      rw [not_nonempty_iff_eq_empty.mp emp, sum_empty]
      positivity
  have maps : ∀ χ ∈ T, wt v S χ ∈ range (S.card+1) :=
    fun χ _ => mem_range.mpr (Nat.lt_succ_of_le (wt_le v S χ))
  calc
    _ = ∑ b ∈ range (S.card+1), ∑ χ ∈ T with wt v S χ = b, f χ :=
      (sum_fiberwise_of_maps_to maps f).symm
    _ ≤ ∑ _ ∈ range (S.card+1), (ann v S).card * Real.exp (-c*L/4) :=
      sum_le_sum fun b _ => ball b
    _ = ((S.card:ℝ)+1) * ((ann v S).card * Real.exp (-c*L/4)) := by simp
    _ < _ := by
      have he := Real.exp_lt_exp.mpr (show log ((S.card:ℝ)+1) + (-c*L/4) < 0 by linarith)
      rw [Real.exp_add,Real.exp_log (by positivity),Real.exp_zero] at he
      linarith only [mul_lt_mul_of_pos_left he pos]

end PrimeBlocks

namespace PrimeBlocks

open Finset

private theorem strict {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖(1+z)/2‖ < 1 := by
  have d : (0:ℝ) < ‖1-z‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) _
  have e : ‖1+z‖^2 + ‖1-z‖^2 = 2 + 2*‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  nlinarith

def Gap (k : ℕ) (c : ℝ) : Prop :=
  ∀ z : ℂ, z^k = 1 → ‖z‖ = 1 → z ≠ 1 → ‖(1+z)/2‖ ≤ Real.exp (-c)

theorem gap {k : ℕ} (hk : 0 < k) : ∃ c : ℝ, 0 < c ∧ Gap k c := by
  classical
  have aux (T : Finset ℂ) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ T,
      ‖z‖ = 1 → z ≠ 1 → ‖(1+z)/2‖ ≤ Real.exp (-c) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert z T _ ih =>
      obtain ⟨c,hc,h⟩ := ih
      by_cases ok : ‖z‖ = 1 ∧ z ≠ 1
      · have hs := strict ok.1 ok.2
        let d := 1 - ‖(1+z)/2‖
        refine ⟨min c d,lt_min hc (sub_pos.mpr hs),?_⟩
        intro w hw a b
        rcases mem_insert.mp hw with rfl|t
        · apply le_trans _ (Real.add_one_le_exp _)
          have := min_le_right c d
          dsimp only [d] at this ⊢
          linarith
        · exact (h w t a b).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
      · refine ⟨c,hc,?_⟩
        intro w hw a b
        rcases mem_insert.mp hw with rfl|t
        · exact False.elim (ok ⟨a,b⟩)
        · exact h w t a b
  obtain ⟨c,hc,h⟩ := aux (Polynomial.nthRootsFinset k 1)
  exact ⟨c,hc,fun z he => h z ((Polynomial.mem_nthRootsFinset hk 1).mpr he)⟩

variable {ι G : Type*} [AddCommGroup G]

theorem mapped (χ : AddChar G ℂ) (f : ι → G) (T : Finset ι) :
    χ (∑ i ∈ T, f i) = ∏ i ∈ T, χ (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => rw [sum_insert hi,prod_insert hi,χ.map_add_eq_mul,ih]

noncomputable def coeff (v : ι → G) (S : Finset ι) (y : G) (χ : AddChar G ℂ) : ℂ :=
  χ (-y) * ∏ i ∈ S, ((1+χ (v i))/2)

variable [Fintype G] (v : ι → G)

theorem decay {k : ℕ} (hk : ∀ x : G, k • x = 0) {c : ℝ} (g : Gap k c)
    (S : Finset ι) (y : G) (χ : AddChar G ℂ) :
    ‖coeff v S y χ‖ ≤ Real.exp (-c * wt v S χ) := by
  classical
  rw [coeff, norm_mul, χ.norm_apply, one_mul, norm_prod]
  calc
    _ ≤ ∏ i ∈ S, if χ (v i) ≠ 1 then Real.exp (-c) else (1:ℝ) := by
      refine prod_le_prod (fun i _ => norm_nonneg _) ?_
      intro i _
      split
      · rename_i ne
        exact g _ (by rw [← χ.map_nsmul_eq_pow,hk,χ.map_zero_eq_one]) (χ.norm_apply _) ne
      · rename_i eq
        rw [not_not.mp eq]
        norm_num
    _ = _ := by
      rw [← prod_filter, prod_const, ← Real.exp_nat_mul, mul_comm]
      rfl

theorem trivial_coeff {S : Finset ι} (a : ι → ℕ)
    {χ : AddChar G ℂ} (h : χ ∈ ann v S) :
    coeff v S (∑ i ∈ S, a i • v i) χ = 1 := by
  have eq : χ (∑ i ∈ S, a i • v i) = 1 := by
    rw [mapped]
    exact prod_eq_one fun i hi => by rw [χ.map_nsmul_eq_pow,(mem_ann v).mp h i hi,one_pow]
  have neg : χ (-(∑ i ∈ S, a i • v i)) = 1 := by
    have e := χ.map_add_eq_mul (-(∑ i ∈ S, a i • v i)) (∑ i ∈ S, a i • v i)
    rwa [neg_add_cancel,χ.map_zero_eq_one,eq,mul_one,eq_comm] at e
  rw [coeff,neg,one_mul]
  refine prod_eq_one fun i hi => ?_
  rw [(mem_ann v).mp h i hi]
  norm_num

theorem vanish {S : Finset ι} {y : G} (h : ∀ T ⊆ S, ∑ i ∈ T, v i ≠ y) :
    ∑ χ : AddChar G ℂ, coeff v S y χ = 0 := by
  classical
  have eq (χ : AddChar G ℂ) : coeff v S y χ =
      (∑ T ∈ S.powerset, χ (-y + ∑ i ∈ T, v i)) / 2^S.card := by
    rw [coeff,prod_div_distrib,prod_const,prod_one_add,← mul_div_assoc,mul_sum]
    simp_rw [χ.map_add_eq_mul, mapped]
  simp_rw [eq]
  rw [← sum_div,sum_comm]
  have z : (∑ T ∈ S.powerset, ∑ χ : AddChar G ℂ, χ (-y + ∑ i ∈ T, v i)) = 0 := by
    apply sum_eq_zero
    intro T hT
    rw [AddChar.sum_apply_eq_ite,if_neg]
    intro e
    exact h T (mem_powerset.mp hT) (neg_add_eq_zero.mp e).symm
  rw [z,zero_div]

theorem represent [DecidableEq ι] {S : Finset ι} {k : ℕ}
    (hk : ∀ x : G, k • x = 0) {L c : ℝ} (hL : 0 < L)
    (hc : 0 < c) (g : Gap k c) (h : Spread v S L)
    (budget : 2 * (2 + 16 * Real.log (1 + Real.log (Fintype.card G))) ≤ L*c)
    (slack : Real.log ((S.card:ℝ) + 1) < c*L/4) (a : ι → ℕ) :
    ∃ T ⊆ S, ∑ i ∈ T, v i = ∑ i ∈ S, a i • v i := by
  classical
  by_contra! no
  let y := ∑ i ∈ S, a i • v i
  let f := coeff v S y
  let D := ann v S
  have t : ∑ χ ∈ D, f χ = (D.card:ℂ) := by
    calc
      _ = ∑ _χ ∈ D, (1:ℂ) := sum_congr rfl fun _ hm => trivial_coeff v a hm
      _ = _ := by simp
  have e : (∑ χ ∈ univ \ D, f χ) + ∑ χ ∈ D, f χ = 0 :=
    (sum_sdiff (subset_univ D)).trans (vanish v no)
  rw [t,← eq_neg_iff_add_eq_zero] at e
  have low : ‖∑ χ ∈ univ \ D, f χ‖ < (D.card:ℝ) :=
    lt_of_le_of_lt (norm_sum_le _ _) (mass_lt v hL hc h budget slack _
      (fun _ hx => (mem_sdiff.mp hx).2) _ (fun χ _ => decay v hk g S y χ))
  rw [e,norm_neg,Complex.norm_natCast] at low
  exact lt_irrefl _ low

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

/-- In a finite family of vectors modulo any k>0, a deletion of size
O_k(i d) suffices, where d is the dimension, and both d and the
number of vectors are at most 2^i. -/
theorem finite {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ i d : ℕ, 1 ≤ i → d ≤ 2^i →
      ∀ (v : ℕ → Fin d → ZMod k) (A : Finset ℕ), A.card ≤ 2^i →
        ∃ S ⊆ A, ((A \ S).card : ℝ) ≤ C*i*d ∧
          ∀ f : ℕ → ℕ, ∃ T ⊆ S, ∑ p ∈ T, v p = ∑ p ∈ S, f p • v p := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨c,hc,g⟩ := gap hk
  have hp : 0 ≤ log k := log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)
  let K := 80*(1+log k)/c
  have Kp : 0 < K := by dsimp [K]; positivity
  refine ⟨K*(1+log k),by positivity,?_⟩
  intro i d hi hd v A hA
  let L := K*i
  have ho : (1:ℝ) ≤ i := by exact_mod_cast hi
  have Lp : 0 < L := mul_pos Kp (by linarith)
  have le : 80*((i:ℝ)+log k) ≤ L*c := by
    dsimp [L,K]
    rw [mul_right_comm,div_mul_cancel₀ _ hc.ne']
    nlinarith
  have card : log (Fintype.card (Fin d → ZMod k)) = d * log k := by
    rw [Fintype.card_pi_const,ZMod.card,Nat.cast_pow,log_pow]
  have exp2 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have budget : 2 * (2 + 16 * log (1 + log (Fintype.card (Fin d → ZMod k)))) ≤ L*c := by
    rw [card]
    have h : log (1 + d*log k) ≤ log ((2:ℝ)^i * (1+log k)) := by
      refine log_le_log (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 2^i by exact_mod_cast hd) hp]
    rw [log_mul (by positivity) (by positivity),log_pow] at h
    have l2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ i by positivity),
      log_le_sub_one_of_pos (show 0 < 1 + log k by positivity)]
  obtain ⟨S,sub,sp,bound⟩ := choose v A Lp.le
  have slack : log ((S.card:ℝ)+1) < c*L/4 := by
    have s : (S.card:ℝ) ≤ 2^i := by exact_mod_cast (card_le_card sub).trans hA
    have h := log_le_log (show (0:ℝ) < S.card+1 by positivity)
      (show (S.card:ℝ)+1 ≤ 2^(i+1) by rw [pow_succ]; linarith)
    rw [log_pow,Nat.cast_add,Nat.cast_one] at h
    have l2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ (i:ℝ)+1 by positivity)]
  refine ⟨S,sub,bound.trans ?_,?_⟩
  · rw [card]
    dsimp [L]
    nlinarith [show 0 ≤ K*i*d by positivity]
  · exact represent v (fun x => by
      funext j
      simp [Pi.smul_apply, nsmul_eq_mul]) Lp hc g sp budget slack

end PrimeBlocks

namespace PrimeBlocks

open Finset

def Complete (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∃ T : Finset ℕ, T ⊆ S ∧ ∃ u w : ℕ, 0 < w ∧
    (∏ p ∈ S, (p+1)^(f p))*u^k = (∏ p ∈ T, (p+1))*w^k

theorem reconstruct {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (h : n.primeFactors ⊆ P) :
    (∏ p ∈ P, p^(n.factorization p)) = n := by
  refine (prod_subset h ?_).symm.trans (Nat.prod_primeFactors_pow_factorization hn).symm
  intro p _ hp
  rw [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp
    (by rwa [Nat.support_factorization]),pow_zero]

/-- Clear the two denominators using the quotients of ordinary exponents. -/
theorem clear_power {k x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (same : ∀ q : ℕ, q.Prime →
      (x.factorization q : ZMod k) = (y.factorization q : ZMod k)) :
    ∃ u w : ℕ, 0 < w ∧ x*u^k = y*w^k := by
  let P := x.primeFactors ∪ y.primeFactors
  have hp (q : ℕ) (hq : q ∈ P) : q.Prime :=
    (mem_union.mp hq).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  let F := fun n : ℕ => ∏ q ∈ P, q^(n.factorization q/k)
  have e : (∏ q ∈ P, q^(x.factorization q))*F y^k =
      (∏ q ∈ P, q^(y.factorization q))*F x^k := by
    dsimp only [F]
    rw [← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (same q (hp q hq))
    have u := Nat.mod_add_div' (x.factorization q) k
    have w := Nat.mod_add_div' (y.factorization q) k
    congr 1
    omega
  rw [reconstruct hx (subset_union_left (s₂ := y.primeFactors)),
    reconstruct hy (subset_union_right (s₁ := x.primeFactors))] at e
  exact ⟨_,_,prod_pos (fun q hq => pow_pos (hp q hq).pos _),e⟩

def Smooth (d n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → q ≤ d

noncomputable def vector (k d p : ℕ) (j : Fin d) : ZMod k :=
  ((p+1).factorization (j.val+1) : ZMod k)

theorem complete_of_vector {k d : ℕ} {S : Finset ℕ}
    (sm : ∀ p ∈ S, Smooth d (p+1))
    (rep : ∀ f : ℕ → ℕ, ∃ T ⊆ S,
      ∑ p ∈ T, vector k d p = ∑ p ∈ S, f p • vector k d p) :
    Complete k S := by
  intro f
  obtain ⟨T,ts,h⟩ := rep f
  refine ⟨T,ts,clear_power (by positivity) (by positivity) ?_⟩
  intro q hq
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_prod_apply (fun _ _ => by positivity)]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_sum,Nat.cast_mul]
  by_cases le : q ≤ d
  · let j : Fin d := ⟨q-1,by have := hq.two_le; omega⟩
    have eq : j.val+1=q := by dsimp [j]; have := hq.two_le; omega
    have hh := congrFun h j
    simp only [Finset.sum_apply, Pi.smul_apply, vector, eq] at hh
    simp only [nsmul_eq_mul] at hh
    exact hh.symm
  have z (p : ℕ) (hp : p ∈ S) : (p+1).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun dv => le (sm _ hp q hq dv))
  rw [sum_eq_zero (fun p hp => by rw [z p hp]; simp),
    sum_eq_zero (fun p hp => by rw [z p (ts hp)]; simp)]

theorem smooth_blocks {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ i d : ℕ, 1 ≤ i → d ≤ 2^i →
      ∀ A : Finset ℕ, A.card ≤ 2^i → (∀ p ∈ A, Smooth d (p+1)) →
        ∃ S ⊆ A, ((A \ S).card : ℝ) ≤ C*i*d ∧ Complete k S := by
  obtain ⟨C,pos,h⟩ := finite hk
  refine ⟨C,pos,?_⟩
  intro i d hi hd A sz sm
  obtain ⟨S,sub,le,rep⟩ := h i d hi hd (vector k d) A sz
  exact ⟨S,sub,le,complete_of_vector (fun p hp => sm p (sub hp)) rep⟩

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

def PrimeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

theorem PrimeSet.sub {P s : Finset ℕ} (h : PrimeSet P) (a : s ⊆ P) : PrimeSet s :=
  fun p hp => h p (a hp)

theorem in_primes (n : ℕ) : PrimeSet (Nat.primesLE n) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2

theorem PrimeSet.pos {P : Finset ℕ} (h : PrimeSet P) : 0 < modulus P :=
  prod_pos fun p hp => (h p hp).pos

theorem PrimeSet.eq {P : Finset ℕ} (h : PrimeSet P) : (modulus P).primeFactors = P :=
  Nat.primeFactors_prod h

theorem PrimeSet.inj {P : Finset ℕ} (h : PrimeSet P) :
    Set.InjOn modulus (↑P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht e
  have a := (h.sub (mem_powerset.mp hs)).eq
  have b := (h.sub (mem_powerset.mp ht)).eq
  rw [e,b] at a
  exact a.symm

theorem PrimeSet.log_eq {s : Finset ℕ} (h : PrimeSet s) :
    log (modulus s) = ∑ p ∈ s, log p := by
  rw [modulus,Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (h p hp).ne_zero)]

theorem log_ge_zero {p : ℕ} (hp : 0 < p) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)

theorem harmonic_Icc (n : ℕ) :
    ∑ a ∈ Icc 1 n, (a:ℝ)⁻¹ = harmonic n := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

theorem log_sieve_aux (n p : ℕ) (hp : 0 < p) (le : p ≤ n) :
    (n:ℝ)/p ≤ 2*(↑(n/p) : ℝ) := by
  have t := Nat.mod_lt n hp
  have u := Nat.mod_add_div' n p
  have v : p ≤ (n/p)*p := by
    have w : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using le)
    simpa using Nat.mul_le_mul_right p w
  apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)).mpr
  exact_mod_cast (show n ≤ 2*(n/p)*p by rw [mul_assoc]; omega)

/-- An elementary bound obtained by counting the multiples of small primes. -/
theorem log_sieve (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE n, log p / p ≤ 2 * log n := by
  have small (m : ℕ) (hm : m ∈ range n) :
      ∑ p ∈ Nat.primesLE n with p ∣ m+1, log p ≤ log n := by
    let Q := (Nat.primesLE n).filter fun p => p ∣ m+1
    have h := (in_primes n).sub (show Q ⊆ Nat.primesLE n from filter_subset _ _)
    have sub : Q ⊆ (m+1).primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨h _ hp,(mem_filter.mp hp).2,by omega⟩
    have le := (Nat.le_of_dvd (by omega : 0 < m+1)
      (Nat.prod_primeFactors_dvd (m+1))).trans (mem_range.mp hm)
    have d : modulus Q ∣ ∏ p ∈ (m+1).primeFactors, p := prod_dvd_prod_of_subset _ _ _ sub
    have ub := (Nat.le_of_dvd ((show PrimeSet (m+1).primeFactors from
      fun _ hp => Nat.prime_of_mem_primeFactors hp).pos) d).trans le
    rw [← h.log_eq]
    exact log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast ub)
  have count : (∑ p ∈ Nat.primesLE n, (↑(n/p):ℝ) * log p) ≤ n * log n := by
    calc
      _ = ∑ p ∈ Nat.primesLE n, ∑ m ∈ range n, if p ∣ m+1 then log p else 0 := by
        simp_rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
      _ = ∑ m ∈ range n, ∑ p ∈ Nat.primesLE n with p ∣ m+1, log p := by
        rw [sum_comm]
        simp_rw [sum_filter]
      _ ≤ ∑ _m ∈ range n, log n := sum_le_sum small
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, 2*((↑(n/p):ℝ)*log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
      have h := mul_le_mul_of_nonneg_right (log_sieve_aux n p pr.pos le) (log_ge_zero pr.pos)
      convert h using 1 <;> ring
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- A squarefree modulus identifies a unique subset of the prime set. -/
def truncSet (P : Finset ℕ) (D : ℕ) := P.powerset.filter fun s => modulus s ≤ D

theorem PrimeSet.image_sub {P : Finset ℕ} (hp : PrimeSet P) (D : ℕ) :
    (truncSet P D).image modulus ⊆ Icc 1 D := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨h,le⟩ := mem_filter.mp hs
  exact mem_Icc.mpr ⟨(hp.sub (mem_powerset.mp h)).pos,le⟩

theorem PrimeSet.count {P : Finset ℕ} (hp : PrimeSet P) (D : ℕ) :
    (truncSet P D).card ≤ D := by
  have h := card_le_card (hp.image_sub D)
  rw [card_image_of_injOn (hp.inj.mono (show truncSet P D ⊆ P.powerset from filter_subset _ _)), Nat.card_Icc] at h
  omega

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

/-- The weighted mean of the logarithm of the squarefree modulus. -/
theorem first_moment {P : Finset ℕ} (hp : PrimeSet P) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, w p)*log (modulus s)) =
    (∏ p ∈ P, (1+w p)) * ∑ p ∈ P, w p / (1+w p) * log p := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p P ha ih =>
    have sub : P ⊆ insert p P := subset_insert _ _
    have hP := hp.sub sub
    have h := ih hP (fun x hx => hw x (sub hx))
    have wp := hw p (mem_insert_self _ _)
    have pr := hp p (mem_insert_self _ _)
    have val (s : Finset ℕ) (hs : s ∈ P.powerset) :
        (∏ x ∈ insert p s, w x) * log (modulus (insert p s)) =
        w p * log p * (∏ x ∈ s, w x) + w p * ((∏ x ∈ s, w x) * log (modulus s)) := by
      have he : p ∉ s := fun he => ha (mem_powerset.mp hs he)
      have pos := (hP.sub (mem_powerset.mp hs)).pos
      have eq : modulus (insert p s) = p * modulus s := prod_insert he
      rw [eq,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast pos.ne'),
        prod_insert he]
      ring
    rw [sum_powerset_insert ha, sum_congr (s₁ := P.powerset) rfl val,
      sum_add_distrib,← mul_sum,← mul_sum, h,← prod_one_add,
      prod_insert ha,sum_insert ha]
    have nz : 1 + w p ≠ 0 := by positivity
    field_simp
    ring

/-- Truncating at twice the mean log modulus keeps at least half of the weight. -/
theorem truncate {P : Finset ℕ} (hp : PrimeSet P) (w : ℕ → ℝ) (D : ℕ)
    (hd : 1 < D) (hw : ∀ p ∈ P, 0 ≤ w p)
    (cut : 2 * (∑ p ∈ P, w p / (1+w p) * log p) ≤ log D) :
    (∏ p ∈ P, (1+w p)) ≤ 2 * ∑ s ∈ truncSet P D, ∏ p ∈ s, w p := by
  let total := ∏ p ∈ P, (1+w p)
  have pos : 0 ≤ total := prod_nonneg fun p hp' => by linarith [hw p hp']
  have dd := log_pos (show (1:ℝ) < D by exact_mod_cast hd)
  have major : total * log D ≤
      log D * (∑ s ∈ truncSet P D, ∏ p ∈ s, w p) +
        ∑ s ∈ P.powerset, (∏ p ∈ s, w p)*log (modulus s) := by
    dsimp [total,truncSet]
    rw [prod_one_add,sum_mul,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have sub := mem_powerset.mp hs
    have non : 0 ≤ ∏ p ∈ s, w p := prod_nonneg fun p ht => hw p (sub ht)
    have sm := (hp.sub sub).pos
    split
    · linarith only [mul_nonneg non (log_ge_zero sm)]
    · rename_i lt
      have opp : D ≤ modulus s := le_of_not_ge lt
      have h := log_le_log (show (0:ℝ) < D by exact_mod_cast Nat.zero_lt_of_lt hd)
        (show (D:ℝ) ≤ modulus s by exact_mod_cast opp)
      linarith only [mul_le_mul_of_nonneg_left h non]
  rw [first_moment hp w hw] at major
  apply le_of_mul_le_mul_right _ dd
  dsimp only [total] at major pos
  linarith only [major,mul_le_mul_of_nonneg_left cut pos]

noncomputable def euler (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE n, (1+(p:ℝ)⁻¹)

theorem upper_euler (n : ℕ) (hn : 1 < n) :
    euler n ≤ 2*(1+4*log n) := by
  have aux : 2 * (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹)*log p) ≤ log ((n^4:ℕ) : ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have h : (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹)*log p)
        ≤ ∑ p ∈ Nat.primesLE n, log p / p := by
      apply sum_le_sum
      intro p hp
      have hq := (in_primes n p hp).pos
      have le : (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ :=
        div_le_self (by positivity) (by simp)
      rw [div_eq_mul_inv (log p), mul_comm (log _)]
      exact mul_le_mul_of_nonneg_right le (log_ge_zero hq)
    norm_num only [Nat.cast_ofNat]
    linarith [log_sieve n (by omega)]
  have t := truncate (in_primes n) (fun p => (p:ℝ)⁻¹) (n^4) (one_lt_pow₀ hn (by decide))
    (fun p _ => by positivity) aux
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let A := truncSet (Nat.primesLE n) (n^4)
  calc
    _ = ∑ x ∈ A.image modulus, (x:ℝ)⁻¹ := by
      rw [sum_image ((in_primes n).inj.mono (show A ⊆ _ from filter_subset _ _))]
      simp only [modulus,Nat.cast_prod,prod_inv_distrib,A]
    _ ≤ ∑ x ∈ Icc 1 (n^4), (x:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg ((in_primes n).image_sub (n^4)) (by intros; positivity)
    _ ≤ _ := by
      rw [harmonic_Icc]
      have h := harmonic_le_one_add_log (n^4)
      rw [Nat.cast_pow,log_pow] at h
      norm_num at h
      exact h

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

theorem sum_sq_inverse (n : ℕ) : (∑ i ∈ Icc 1 n, ((i:ℝ)^2)⁻¹) ≤ 2 := by
  have aux (m : ℕ) :
      (∑ i ∈ Icc 1 m, ((i:ℝ)^2)⁻¹) ≤ (2:ℝ)-2/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), Nat.cast_add, Nat.cast_one]
      refine (add_le_add_left ih _).trans ?_
      have hm : (0:ℝ) ≤ m := by positivity
      field_simp
      nlinarith
  exact (aux n).trans (sub_le_self _ (by positivity))

theorem lower_euler (n : ℕ) (hn : 0 < n) : log n ≤ 2*euler n := by
  let P := Nat.primesLE n
  let U := Icc 1 n ×ˢ P.powerset
  let F : ℕ × Finset ℕ → ℕ := fun x => x.1^2 * modulus x.2
  have sub : Icc 1 n ⊆ U.image F := by
    intro x hx
    obtain ⟨lo,le⟩ := mem_Icc.mp hx
    obtain ⟨a,b,ha,hb,e,sq⟩ := Nat.sq_mul_squarefree_of_pos lo
    have dv : a ∣ x := e ▸ dvd_mul_left a (b^2)
    have ub : b ≤ n := (Nat.le_of_dvd lo (show b ∣ x by
      rw [← e]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).trans le
    have ss : a.primeFactors ⊆ P := by
      intro p hp
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd lo ((Nat.dvd_of_mem_primeFactors hp).trans dv)).trans le,
         Nat.prime_of_mem_primeFactors hp⟩
    refine mem_image.mpr ⟨(b,a.primeFactors),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hb,ub⟩,mem_powerset.mpr ss⟩,?_⟩
    dsimp only [F,modulus]
    rw [Nat.prod_primeFactors_of_squarefree sq,e]
  have ub : 0 ≤ euler n := prod_nonneg fun _ _ => by positivity
  calc
    log n ≤ log (↑(n+1 : ℕ)) :=
      log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)
    _ ≤ harmonic n := log_add_one_le_harmonic n
    _ = ∑ x ∈ Icc 1 n, (x:ℝ)⁻¹ := (harmonic_Icc n).symm
    _ ≤ ∑ x ∈ U.image F, (x:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ x ∈ U, (F x : ℝ)⁻¹ := sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ i ∈ Icc 1 n, ((i:ℝ)^2)⁻¹)*euler n := by
      rw [euler,prod_one_add,sum_mul]
      dsimp only [U,P]
      rw [sum_product]
      simp_rw [mul_sum]
      simp only [F,modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,mul_inv,prod_inv_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_sq_inverse n) ub

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

/-- Use primes larger than the multiplier to avoid a degenerate residue. -/
def interval (M Y : ℕ) := Nat.primesLE Y \ Nat.primesLE M

noncomputable def gain (p : ℕ) : ℝ := 2/((p:ℝ)-2)

noncomputable def score (P : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ s ∈ truncSet P D, ∏ p ∈ s, gain p

theorem interval_spec {M Y p : ℕ} (h : p ∈ interval M Y) :
    M < p ∧ p ≤ Y ∧ Nat.Prime p := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  have h' := Nat.mem_primesLE.mp ha
  exact ⟨lt_of_not_ge (fun le => hb (Nat.mem_primesLE.mpr ⟨le,h'.2⟩)),h'⟩

theorem interval_primes (M Y : ℕ) : PrimeSet (interval M Y) :=
  (in_primes Y).sub sdiff_subset

theorem gain_bound {p : ℕ} (h : 4 ≤ p) : 0 < gain p ∧ gain p ≤ 1 := by
  have t : (4:ℝ) ≤ p := by exact_mod_cast h
  have hp : 0 < (p:ℝ)-2 := by linarith
  exact ⟨div_pos (by norm_num) hp, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem gain_sym {p : ℕ} (h : 4 ≤ p) :
    gain p/(1+gain p) = 2/(p:ℝ) := by
  have t : (4:ℝ) ≤ p := by exact_mod_cast h
  have h0 : 0 < (p:ℝ)-2 := by linarith
  have p0 : 0 < (p:ℝ) := by linarith
  unfold gain
  field_simp
  ring

theorem gain_ge_sq {p : ℕ} (h : 4 ≤ p) :
    (1+(p:ℝ)⁻¹)^2 ≤ 1+gain p := by
  have t : (4:ℝ) ≤ p := by exact_mod_cast h
  have h0 : 0 < (p:ℝ)-2 := by linarith
  have p0 : 0 < (p:ℝ) := by linarith
  unfold gain
  field_simp
  nlinarith

theorem score_one {M Y D : ℕ} (hm : 3 ≤ M) (hd : 1 ≤ D) :
    1 ≤ score (interval M Y) D := by
  let P := interval M Y
  have hem : (∅ : Finset ℕ) ∈ truncSet P D := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [modulus] using hd⟩
  have h := single_le_sum (s := truncSet P D) (f := fun s => ∏ p ∈ s, gain p)
    (fun s hs => prod_nonneg fun p hp => (gain_bound
      (show 4 ≤ p by
        have a := (interval_spec (mem_powerset.mp (mem_filter.mp hs).1 hp)).1
        omega)).1.le) hem
  rw [prod_empty] at h
  exact h

theorem score_lower {M Y : ℕ} (hm : 3 ≤ M) (hy : M ≤ Y) :
    (log Y)^2 ≤ 32*(1+4*log M)^2 * score (interval M Y) (Y^8) := by
  let P := interval M Y
  have y : 1 < Y := by omega
  have mp : 1 < M := by omega
  have p4 (p : ℕ) (h : p ∈ P) : 4 ≤ p := by
    have := (interval_spec h).1
    omega
  have sub : Nat.primesLE M ⊆ Nat.primesLE Y := by
    intro p h
    obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨le.trans hy,hp⟩
  have w : 2 * (∑ p ∈ P, gain p / (1+gain p) * log p) ≤ log ((Y^8:ℕ) : ℝ) := by
    have e : (∑ p ∈ P, gain p / (1+gain p) * log p) =
        2 * ∑ p ∈ P, log p / p := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by rw [gain_sym (p4 p hp)]; ring
    have j : (∑ p ∈ P, log p / p) ≤ ∑ p ∈ Nat.primesLE Y, log p / p :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p hp _ => div_nonneg (log_ge_zero (in_primes Y _ hp).pos) (by positivity))
    rw [Nat.cast_pow,log_pow,e]
    norm_num only [Nat.cast_ofNat]
    linarith [log_sieve Y (by omega)]
  have ht := truncate (interval_primes M Y) gain (Y^8)
    (one_lt_pow₀ y (by decide)) (fun p h => (gain_bound (p4 p h)).1.le) w
  let A := ∏ p ∈ P, (1+(p:ℝ)⁻¹)
  have hA : 0 ≤ A := prod_nonneg fun _ _ => by positivity
  have eq : euler Y = A * euler M := (prod_sdiff sub).symm
  have upper : log Y ≤ 4*(1+4*log M)*A := by
    have t := lower_euler Y (by omega)
    rw [eq] at t
    linarith [mul_le_mul_of_nonneg_left (upper_euler M mp) hA]
  have sq : A^2 ≤ 2 * score P (Y^8) := by
    refine le_trans ?_ ht
    dsimp only [A]
    rw [← prod_pow]
    exact prod_le_prod (fun _ _ => sq_nonneg _) fun p hp => gain_ge_sq (p4 p hp)
  have z := pow_le_pow_left₀ (log_ge_zero (by omega : 0 < Y)) upper 2
  calc
    _ ≤ 16*(1+4*log M)^2*(A^2) := z.trans_eq (by ring)
    _ ≤ 16*(1+4*log M)^2*(2*score P (Y^8)) := by gcongr
    _ = _ := by dsimp [P]; ring

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

/-- An arithmetic function of period n with mean a over one full period. -/
def Average (n : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ x y : ℕ, x ≡ y [MOD n] → f x = f y) ∧ ∑ x ∈ range n, f x = n*a

theorem Average.mul {m n : ℕ} {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Average m f a) (hg : Average n g b)
    (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    Average (m*n) (fun x => f x*g x) (a*b) := by
  constructor
  · intro x y h
    dsimp only
    rw [hf.1 x y (h.of_dvd (dvd_mul_right m n)),hg.1 x y (h.of_dvd (dvd_mul_left n m))]
  let r : ℕ → ℕ × ℕ := fun x => (x%m,x%n)
  have inj : Set.InjOn r (↑(range (m*n)) : Set ℕ) := by
    intro x hx y hy eq
    have e : x ≡ y [MOD m*n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at e
  have im : (range (m*n)).image r = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hn)⟩
    · simp [card_product,card_image_of_injOn inj]
  calc
    _ = ∑ x ∈ range (m*n), f (x%m)*g (x%n) := by
      refine sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← hf.1 _ x (Nat.mod_mod x m),← hg.1 _ x (Nat.mod_mod x n)]
    _ = ∑ z ∈ range m ×ˢ range n, f z.1*g z.2 := by
      rw [← im,sum_image inj]
    _ = _ := by
      rw [sum_product]
      simp_rw [← mul_sum,hg.2,← sum_mul,hf.2,Nat.cast_mul]
      ring

theorem Average.whole {n : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Average n f a) (k : ℕ) :
    ∑ x ∈ range (n*k), f x = ((n*k:ℕ):ℝ)*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have e : ∑ x ∈ range n, f (n*k+x) = n*a := by
      refine Eq.trans (sum_congr rfl (g := f) ?_) h.2
      intro x _
      apply h.1
      simp [Nat.ModEq]
    rw [e,Nat.cast_add,add_mul]

theorem Average.bound {n : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Average n f a)
    (hp : 0 < n) (ha : 0 ≤ a) (h1 : ∀ x, f x ≤ 1) (N : ℕ) :
    ∑ x ∈ range N, f x ≤ N*a+n := by
  have e := Nat.div_add_mod N n
  have ef : (∑ x ∈ range N, f x) =
      (∑ x ∈ range (n*(N/n)), f x) + ∑ x ∈ range (N%n), f (n*(N/n)+x) := by
    rw [← sum_range_add,e]
  rw [ef,h.whole]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ ha) ?_
  · exact_mod_cast Nat.mul_div_le N n
  calc
    _ ≤ ∑ _ ∈ range (N%n), (1:ℝ) := sum_le_sum fun x _ => h1 _
    _ = ↑(N%n) := by simp
    _ ≤ _ := by exact_mod_cast (Nat.mod_lt N hp).le

/-- Periods at distinct primes are coprime. Their expectations therefore multiply. -/
theorem average_product {P : Finset ℕ} (hp : PrimeSet P) (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : ∀ p ∈ P, Average p (f p) (a p)) :
    Average (modulus P) (fun x => ∏ p ∈ P, f p x) (∏ p ∈ P, a p) := by
  induction P using Finset.induction_on with
  | empty => simp [Average,modulus]
  | @insert p P he ih =>
    have sub : P ⊆ insert p P := subset_insert _ _
    have pr := hp p (mem_insert_self _ _)
    have hP := hp.sub sub
    have hc : p.Coprime (modulus P) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro d
      exact he (hP.eq ▸ (Nat.mem_primeFactors.mpr ⟨pr,d,hP.pos.ne'⟩))
    have m := (h p (mem_insert_self _ _)).mul (ih hP (fun x hx => h x (sub hx)))
      pr.pos hP.pos hc
    simp only [modulus,prod_insert he] at m ⊢
    exact m

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def residue (m p : ℕ) := ((m : ZMod p)⁻¹).val

theorem inv_residue {m p : ℕ} (h : m.Coprime p) : m * residue m p ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
  exact ZMod.mul_val_inv h

theorem residue_bounds {m p : ℕ} (hm : 0 < m) (lt : m < p) (hp : p.Prime) :
    0 < residue m p ∧ residue m p < p := by
  have co : m.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => lt.not_ge (Nat.le_of_dvd hm h))).symm
  let _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ZMod.val_lt _⟩
  by_contra! bad
  have eq := inv_residue co
  rw [show residue m p = 0 by omega, mul_zero,Nat.ModEq,Nat.zero_mod,
    Nat.mod_eq_of_lt hp.one_lt] at eq
  omega

/-- The two exceptional residues for the forms x and mx-1. -/
def exceptional (m p x : ℕ) : Prop := x%p = 0 ∨ x%p = residue m p

noncomputable def atom (m p x : ℕ) : ℝ := by
  classical
  exact if exceptional m p x then -1 else gain p

theorem atom_le (m x : ℕ) {p : ℕ} (h4 : 4 ≤ p) : |atom m p x| ≤ 1 := by
  classical
  unfold atom
  split
  · norm_num
  rw [abs_of_pos (gain_bound h4).1]
  exact (gain_bound h4).2

theorem atom_eq {m x y p : ℕ} (hm : 0 < m) (lt : m < p) (hp : p.Prime)
    (hx : x.Prime) (hy : y.Prime) (px : p < x) (py : p < y) (e : y+1 = m*x) :
    atom m p x = gain p := by
  classical
  refine if_neg ?_
  rintro (he | he)
  · exact px.ne ((Nat.prime_dvd_prime_iff_eq hp hx).mp (Nat.dvd_of_mod_eq_zero he))
  · have co : m.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => lt.not_ge (Nat.le_of_dvd hm h))).symm
    have t : x ≡ residue m p [MOD p] := by
      rw [Nat.ModEq, he, Nat.mod_eq_of_lt (residue_bounds hm lt hp).2]
    have eq := (t.mul_left m).trans (inv_residue co)
    rw [← e] at eq
    have d : y ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' 1 (by simpa using eq)
    exact py.ne ((Nat.prime_dvd_prime_iff_eq hp hy).mp (Nat.modEq_zero_iff_dvd.mp d))

theorem atom_period (m p x y : ℕ) (h : x ≡ y [MOD p]) : atom m p x = atom m p y := by
  classical
  unfold atom exceptional
  rw [show x%p = y%p from h]

theorem two_classes {m p : ℕ} (hm : 0 < m) (lt : m < p) (hp : p.Prime) (a b : ℝ) :
    (∑ x ∈ range p, if x%p = 0 ∨ x%p = residue m p then a else b) =
      (p:ℝ)*b + 2*(a-b) := by
  obtain ⟨pos,ub⟩ := residue_bounds hm lt hp
  have e (x : ℕ) (hx : x ∈ range p) :
      (if x%p = 0 ∨ x%p = residue m p then a else b) =
      b + (if x=0 then a-b else 0) + (if x=residue m p then a-b else 0) := by
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    by_cases hz : x=0
    · simp [hz,pos.ne]
    by_cases he : x=residue m p <;> simp [hz,he,pos.ne']
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]
  simp [hp.pos,ub]
  ring

theorem centered {m p : ℕ} (hm : 0 < m) (lt : m < p) (hp : p.Prime) (h4 : 4 ≤ p) :
    Average p (atom m p) 0 := by
  classical
  refine ⟨atom_period m p,?_⟩
  have e (x : ℕ) : atom m p x =
      if x%p = 0 ∨ x%p = residue m p then (-1:ℝ) else gain p := by
    unfold atom exceptional
    split <;> rfl
  simp_rw [e]
  rw [two_classes hm lt hp]
  have t : (4:ℝ) ≤ p := by exact_mod_cast h4
  have h0 : 0 < (p:ℝ)-2 := by linarith
  unfold gain
  field_simp
  ring

theorem variance {m p : ℕ} (hm : 0 < m) (lt : m < p) (hp : p.Prime) (h4 : 4 ≤ p) :
    Average p (fun x => atom m p x * atom m p x) (gain p) := by
  classical
  constructor
  · intro x y h
    dsimp only
    rw [atom_period m p x y h]
  have e (x : ℕ) : atom m p x * atom m p x =
      if x%p = 0 ∨ x%p = residue m p then (1:ℝ) else (gain p)^2 := by
    unfold atom exceptional
    split <;> ring
  simp_rw [e]
  rw [two_classes hm lt hp]
  have t : (4:ℝ) ≤ p := by exact_mod_cast h4
  have h0 : 0 < (p:ℝ)-2 := by linarith
  unfold gain
  field_simp
  ring

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def tensor (m : ℕ) (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ s, atom m p x

noncomputable def diag (s t : Finset ℕ) : ℝ :=
  if s=t then ∏ p ∈ s, gain p else 0

/-- Orthogonality of distinct squarefree tensor products of the centered functions. -/
theorem correlation {M Y m : ℕ} (hm : 0 < m) (le : m ≤ M) (hM : 3 ≤ M)
    {s t : Finset ℕ} (hs : s ⊆ interval M Y) (ht : t ⊆ interval M Y) :
    Average (modulus (s ∪ t)) (fun x => tensor m s x * tensor m t x) (diag s t) := by
  let a := fun p : ℕ => if p ∈ s ∧ p ∈ t then gain p else 0
  let f := fun (p x : ℕ) => (if p ∈ s then atom m p x else 1) *
    (if p ∈ t then atom m p x else 1)
  have sub : s ∪ t ⊆ interval M Y := union_subset hs ht
  have loc : ∀ p ∈ s ∪ t, Average p (f p) (a p) := by
    intro p hp
    obtain ⟨lo,_,pr⟩ := interval_spec (sub hp)
    have hc := centered hm (le.trans_lt lo) pr (by omega)
    have hv := variance hm (le.trans_lt lo) pr (by omega)
    by_cases u : p ∈ s
    · by_cases w : p ∈ t
      · simpa [f,a,u,w] using hv
      · simpa [f,a,u,w] using hc
    · have w := (mem_union.mp hp).resolve_left u
      simpa [f,a,u,w] using hc
  have eq : (fun x => ∏ p ∈ s ∪ t, f p x) = fun x => tensor m s x * tensor m t x := by
    funext x
    dsimp only [f,tensor]
    rw [prod_mul_distrib,← prod_filter,← prod_filter]
    have h1 : (s ∪ t).filter (· ∈ s) = s := by ext; simp
    have h2 : (s ∪ t).filter (· ∈ t) = t := by ext; simp
    rw [h1,h2]
  have di : (∏ p ∈ s ∪ t, a p) = diag s t := by
    by_cases same : s=t
    · subst t
      rw [union_idempotent,diag,if_pos rfl]
      exact prod_congr rfl fun p hp => if_pos ⟨hp,hp⟩
    · have ex : ∃ p ∈ s ∪ t, ¬ (p ∈ s ∧ p ∈ t) := by
        by_contra! no
        exact same (Subset.antisymm (fun i hi => (no i (mem_union_left _ hi)).2)
          (fun i hi => (no i (mem_union_right _ hi)).1))
      obtain ⟨p,hp,hn⟩ := ex
      rw [diag,if_neg same]
      exact prod_eq_zero hp (if_neg hn)
  have out := average_product ((interval_primes M Y).sub sub) f a loc
  rwa [eq,di] at out

theorem tensor_le {M Y : ℕ} (hM : 3 ≤ M) (m x : ℕ)
    {s : Finset ℕ} (hs : s ⊆ interval M Y) : |tensor m s x| ≤ 1 := by
  rw [tensor,Finset.abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun p hp => ?_
  have w := (interval_spec (hs hp)).1
  exact atom_le m x (by omega)

theorem pair_upper {M Y m D : ℕ} (hm : 0 < m) (le : m ≤ M) (hM : 3 ≤ M)
    {s t : Finset ℕ} (hs : s ∈ truncSet (interval M Y) D)
    (ht : t ∈ truncSet (interval M Y) D) (N : ℕ) :
    (∑ x ∈ range N, tensor m s x * tensor m t x) ≤ N * diag s t + (D:ℝ)^2 := by
  obtain ⟨a,lo⟩ := mem_filter.mp hs
  obtain ⟨b,hi⟩ := mem_filter.mp ht
  have sa := mem_powerset.mp a
  have sb := mem_powerset.mp b
  have non : 0 ≤ diag s t := by
    unfold diag
    split
    · apply prod_nonneg
      intro p hp
      have w := (interval_spec (sa hp)).1
      exact (gain_bound (by omega)).1.le
    · exact le_rfl
  have bd (x : ℕ) : tensor m s x * tensor m t x ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ (tensor_le hM m x sa) (abs_nonneg _) (tensor_le hM m x sb)
  have pr := (interval_primes M Y).sub (union_subset sa sb)
  have e : modulus (s ∪ t) * modulus (s ∩ t) = modulus s * modulus t := prod_union_inter
  have pos := ((interval_primes M Y).sub (show s ∩ t ⊆ _ from inter_subset_left.trans sa)).pos
  have ub : modulus (s ∪ t) ≤ D^2 := by
    calc
      _ ≤ modulus (s ∪ t) * modulus (s ∩ t) := Nat.le_mul_of_pos_right _ pos
      _ = modulus s * modulus t := e
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul lo hi
  exact ((correlation hm le hM sa sb).bound pr.pos non bd N).trans
    (add_le_add le_rfl (by exact_mod_cast ub))

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def test (m : ℕ) (P : Finset ℕ) (D x : ℕ) : ℝ :=
  ∑ s ∈ truncSet P D, tensor m s x

/-- The diagonal gives the main term of the square. Incomplete periods
contribute no more than D^4. -/
theorem second_moment {M Y m : ℕ} (hm : 0 < m) (le : m ≤ M) (hM : 3 ≤ M)
    (D N : ℕ) :
    (∑ x ∈ range N, (test m (interval M Y) D x)^2) ≤
      N * score (interval M Y) D + (D:ℝ)^4 := by
  let P := interval M Y
  let A := truncSet P D
  have e (x : ℕ) : (test m P D x)^2 =
      ∑ s ∈ A, ∑ t ∈ A, tensor m s x * tensor m t x := by
    dsimp [test,A]
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  have di (s : Finset ℕ) (hs : s ∈ A) :
      (∑ t ∈ A, ((N:ℝ)*diag s t + (D:ℝ)^2)) =
        N*(∏ p ∈ s, gain p) + A.card*(D:ℝ)^2 := by
    rw [sum_add_distrib,← mul_sum]
    simp [diag,hs]
  calc
    _ = ∑ s ∈ A, ∑ t ∈ A, ∑ x ∈ range N, tensor m s x * tensor m t x := by
      change (∑ x ∈ range N, (test m P D x)^2) = _
      simp_rw [e]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ s ∈ A, ∑ t ∈ A, (N*diag s t + (D:ℝ)^2) :=
      sum_le_sum fun _ hs => sum_le_sum fun _ ht => pair_upper hm le hM hs ht N
    _ = N*score P D + (A.card:ℝ)^2*(D:ℝ)^2 := by
      rw [sum_congr rfl di,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        sq (A.card:ℝ),mul_assoc (A.card:ℝ)]
      rfl
    _ ≤ _ := by
      rw [show (D:ℝ)^4 = (D:ℝ)^2*(D:ℝ)^2 by ring]
      have ub : (A.card : ℝ) ≤ D := by exact_mod_cast (interval_primes M Y).count D
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ub _) (sq_nonneg _))

def Pair (m Y x : ℕ) : Prop :=
  Y < x ∧ x.Prime ∧ ∃ y : ℕ, Y < y ∧ y.Prime ∧ y+1 = m*x

theorem pair_value {M Y m x : ℕ} (hm : 0 < m) (le : m ≤ M)
    (h : Pair m Y x) (D : ℕ) :
    test m (interval M Y) D x = score (interval M Y) D := by
  obtain ⟨gx,hx,y,gy,hy,e⟩ := h
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  obtain ⟨lo,ub,pr⟩ := interval_spec (mem_powerset.mp (mem_filter.mp hs).1 hp)
  exact atom_eq hm (le.trans_lt lo) pr hx hy (ub.trans_lt gx) (ub.trans_lt gy) e

private theorem ratio {x H Z N y E : ℝ} (hh : 1 ≤ H) (hy : 0 < y) (hn : 0 ≤ N)
    (he : 0 ≤ E) (hz : y ≤ Z * H) (h : x * H^2 ≤ N*H + E) :
    x ≤ N*(Z/y)+E := by
  have hp : 0 < H := by linarith
  have r : x ≤ N/H + E := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have e : N/H * H^2 = N*H := by field_simp
    rw [add_mul,e]
    exact h.trans (add_le_add le_rfl (le_mul_of_one_le_right he (one_le_pow₀ hh)))
  apply r.trans
  rw [div_eq_mul_inv]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hy).mpr (by field_simp; linarith)) hn) le_rfl

noncomputable def penalty (M Y : ℕ) : ℝ := 32*(1+4*log M)^2 / (log Y)^2

/-- Uniform upper bound on primes x for which mx-1 is also prime. -/
theorem pair_count {M Y m N : ℕ} (hm : 0 < m) (le : m ≤ M)
    (hM : 3 ≤ M) (hy : M ≤ Y) {T : Finset ℕ}
    (sub : T ⊆ range N) (good : ∀ x ∈ T, Pair m Y x) :
    (T.card : ℝ) ≤ N*penalty M Y + (Y:ℝ)^32 := by
  let D := Y^8
  let P := interval M Y
  have count : (T.card:ℝ) * (score P D)^2 ≤ N * score P D + (D:ℝ)^4 := by
    calc
      _ = ∑ _x ∈ T, (score P D)^2 := by simp
      _ = ∑ x ∈ T, (test m P D x)^2 := sum_congr rfl fun x hx =>
        congrArg (· ^ 2) (pair_value hm le (good x hx) D).symm
      _ ≤ ∑ x ∈ range N, (test m P D x)^2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
      _ ≤ _ := second_moment hm le hM D N
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have y := log_pos (show (1:ℝ)<Y by exact_mod_cast (show 1<Y by omega))
  have est := ratio (score_one hM hd) (sq_pos_of_pos y) (Nat.cast_nonneg _)
    (by positivity) (score_lower hM hy) count
  rwa [show (D:ℝ)^4 = (Y:ℝ)^32 by dsimp [D]; rw [Nat.cast_pow,← pow_mul]] at est

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

def ceiling (i : ℕ) := 2^(i+1) / (i+1)^6

noncomputable def candidates (B i : ℕ) : Finset ℕ := by
  classical
  exact (range (2^(i+1))).filter fun p =>
    p.Prime ∧ B < p ∧ Nat.log 2 p = i ∧ Smooth (ceiling i) (p+1)

theorem mem_candidates {B i p : ℕ} : p ∈ candidates B i ↔
    p.Prime ∧ B < p ∧ Nat.log 2 p = i ∧ Smooth (ceiling i) (p+1) := by
  classical
  rw [candidates,mem_filter,mem_range]
  exact and_iff_right_of_imp fun h => h.2.2.1 ▸ Nat.lt_pow_succ_log_self (by decide) p

def Family (k B : ℕ) (C : ℝ) (F : ℕ → Finset ℕ) : Prop :=
  ∀ i : ℕ, F i ⊆ candidates B i ∧
    (((candidates B i) \ F i).card:ℝ) ≤ C*(i+1:ℕ)*ceiling i ∧ Complete k (F i)

theorem make_family {k : ℕ} (hk : 0 < k) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ F : ℕ → Finset ℕ, Family k B C F := by
  classical
  obtain ⟨C,hC,H⟩ := smooth_blocks hk
  have step (i : ℕ) := H (i+1) (ceiling i) (by omega) (Nat.div_le_self _ _)
    (candidates B i) (by
      rw [candidates]
      exact (card_filter_le _ _).trans (card_range _).le)
    (fun _ hp => (mem_candidates.mp hp).2.2.2)
  choose F h using step
  exact ⟨C,hC,F,h⟩

theorem Family.property {k B : ℕ} {C : ℝ} {F : ℕ → Finset ℕ}
    (h : Family k B C F) :
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (∀ i, Complete k (F i)) := by
  refine ⟨?_,?_,fun i => (h i).2.2⟩
  · intro i p hp
    have w := mem_candidates.mp ((h i).1 hp)
    exact ⟨w.1,w.2.1⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ ha hb =>
      ne ((mem_candidates.mp ((h i).1 ha)).2.2.1.symm.trans
        (mem_candidates.mp ((h j).1 hb)).2.2.1)

noncomputable def losses (B t : ℕ) (F : ℕ → Finset ℕ) :=
  (Icc (t/2) t).biUnion fun i => candidates B i \ F i

theorem loss_bound {k B t X : ℕ} {C : ℝ} {F : ℕ → Finset ℕ}
    (h : Family k B C F) (hc : 0 < C) (hx : 2^t ≤ X) :
    ((losses B t F).card:ℝ) ≤ 64*C*X/((t:ℝ)+1)^4 := by
  have each (i : ℕ) (hi : i ∈ Icc (t/2) t) :
      (((candidates B i) \ F i).card:ℝ) ≤ 64*C*X/((t:ℝ)+1)^5 := by
    obtain ⟨lo,ub⟩ := mem_Icc.mp hi
    refine (h i).2.1.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have step : (t:ℝ)+1 ≤ 2*(((i+1:ℕ):ℝ)) := by
      exact_mod_cast (show t+1 ≤ 2*(i+1) by omega)
    have aux : ceiling i * (i+1)^6 ≤ X*2 :=
      (Nat.div_mul_le_self _ _).trans (by
        rw [pow_succ]
        exact Nat.mul_le_mul_right 2 ((Nat.pow_le_pow_right (by decide) ub).trans hx))
    have ar : (ceiling i:ℝ) * (((i+1:ℕ):ℝ))^6 ≤ (X:ℝ)*2 := by exact_mod_cast aux
    calc
      _ ≤ C*(i+1:ℕ)*ceiling i * (2*(((i+1:ℕ):ℝ)))^5 := by gcongr
      _ = 32*C*((ceiling i:ℝ)*(((i+1:ℕ):ℝ))^6) := by ring
      _ ≤ 32*C*((X:ℝ)*2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ Icc (t/2) t, (((candidates B i) \ F i).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := Icc (t/2) t)
        (t := fun i => candidates B i \ F i))
    _ ≤ ∑ _ ∈ Icc (t/2) t, 64*C*X/((t:ℝ)+1)^5 := sum_le_sum each
    _ ≤ ((t:ℝ)+1)*(64*C*X/((t:ℝ)+1)^5) := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show (Icc (t/2) t).card ≤ t+1 by rw [Nat.card_Icc]; omega)
    _ = _ := by field_simp

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def pair_set (X Y m : ℕ) : Finset ℕ := by
  classical
  exact (range (X/m+1)).filter (Pair m Y)

noncomputable def rough (X M Y : ℕ) : Finset ℕ :=
  (Icc 1 M).biUnion fun m => (pair_set X Y m).image fun q => m*q-1

theorem mem_rough {X M Y q m : ℕ} (hq : Pair m Y q) (hm : m ∈ Icc 1 M)
    (e : m*q ≤ X) : m*q-1 ∈ rough X M Y := by
  classical
  have pos : 0 < m := (mem_Icc.mp hm).1
  have bound := (Nat.le_div_iff_mul_le pos).mpr (show q*m ≤ X by rwa [mul_comm])
  exact mem_biUnion.mpr ⟨m,hm,mem_image.mpr ⟨q,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),hq⟩,rfl⟩⟩

theorem rough_bound {X M Y : ℕ} (hM : 3 ≤ M) (hy : M ≤ Y) (hx : M ≤ X) :
    ((rough X M Y).card:ℝ) ≤
      (2*X*penalty M Y)*(1+log M) + M*(Y:ℝ)^32 := by
  classical
  let U := fun m => (pair_set X Y m).image fun q => m*q-1
  have pn : 0 ≤ penalty M Y := by unfold penalty; positivity
  have each (m : ℕ) (hm : m ∈ Icc 1 M) :
      ((U m).card:ℝ) ≤ (2*X*penalty M Y)*(m:ℝ)⁻¹ + (Y:ℝ)^32 := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lo)
    have a : (U m).card ≤ (pair_set X Y m).card := card_image_le
    have h := pair_count lo hi hM hy
      (show pair_set X Y m ⊆ range (X/m+1) from filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    refine (show ((U m).card:ℝ) ≤ (pair_set X Y m).card by exact_mod_cast a).trans
      (h.trans (add_le_add ?_ le_rfl))
    have w : (((X/m+1:ℕ):ℝ)) ≤ 2*X*(m:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ pos).mpr
      exact_mod_cast (show (X/m+1)*m ≤ 2*X by
        rw [add_mul,one_mul,two_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self X m) (hi.trans hx))
    exact (mul_le_mul_of_nonneg_right w pn).trans_eq (by ring)
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ((U m).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := Icc 1 M) (t := U))
    _ ≤ ∑ m ∈ Icc 1 M, ((2*X*penalty M Y)*(m:ℝ)⁻¹ + (Y:ℝ)^32) := sum_le_sum each
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,harmonic_Icc,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]
      exact add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M)
        (by positivity)) le_rfl

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def omitted (F : ℕ → Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun p => p.Prime ∧ ∀ i, p ∉ F i

theorem bad_divisor {p i t X Y : ℕ} (hp : Nat.Prime p) (hx : p < X)
    (ei : Nat.log 2 p = i) (it : i ≤ t) (lo : (t+1)^6 * Y < p)
    (no : ¬ Smooth (ceiling i) (p+1)) :
    p ∈ rough X ((t+1)^6) Y := by
  unfold Smooth at no
  push Not at no
  obtain ⟨q,hq,dq,gt⟩ := no
  obtain ⟨m,e⟩ := dq
  rw [mul_comm] at e
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro a; rw [a,zero_mul] at e; omega)
  have small : m ≤ (t+1)^6 := by
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.succ_le_succ it) 6)
    have ub : m*q ≤ 2^(i+1) := by
      rw [← e,← ei]
      exact Nat.lt_pow_succ_log_self (by decide) p
    have gt' := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (i+1)^6)).mp gt
    apply (Nat.le_of_mul_le_mul_right _ hq.pos)
    rw [mul_comm ((i+1)^6)]
    exact ub.trans gt'.le
  have y : Y < q := by
    by_contra! h
    have u := Nat.mul_le_mul small h
    omega
  have py : Y < p := by
    have u := Nat.le_mul_of_pos_left Y (show 0 < (t+1)^6 by positivity)
    exact u.trans_lt lo
  have h := mem_rough (X := X) (show Pair m Y q from ⟨y,hq,p,py,hp,e⟩)
    (mem_Icc.mpr ⟨mp,small⟩) (by omega)
  rwa [← e,Nat.add_sub_cancel] at h

theorem outside {F : ℕ → Finset ℕ} {B X t Y : ℕ} (hx : Nat.log 2 X = t) :
    omitted F X ⊆
      (range (B+2^(t/2)+(t+1)^6*Y+1) ∪ losses B t F) ∪ rough X ((t+1)^6) Y := by
  classical
  intro p hp
  obtain ⟨inX,pr,ex⟩ := mem_filter.mp hp
  have lt := mem_range.mp inX
  by_cases small : p ≤ B+2^(t/2)+(t+1)^6*Y
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  let i := Nat.log 2 p
  have it : i ≤ t := by rw [← hx]; exact Nat.log_mono_right lt.le
  have lo : t/2 ≤ i := Nat.le_log_of_pow_le (by decide) (by omega)
  have pos2 : 0 < (2:ℕ)^(t/2) := by positivity
  by_cases sm : Smooth (ceiling i) (p+1)
  · apply mem_union_left
    apply mem_union_right
    exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨lo,it⟩,mem_sdiff.mpr
      ⟨mem_candidates.mpr ⟨pr,by omega,rfl,sm⟩,ex i⟩⟩
  exact mem_union_right _ (bad_divisor pr lt rfl it (by omega) sm)

/-- Up to the dyadic endpoints, every omission either comes from the finite
vector deletion or from a pair of primes x, mx - 1 with small m. -/
theorem omitted_bound {k B X t Y : ℕ} {C : ℝ} {F : ℕ → Finset ℕ}
    (h : Family k B C F) (hc : 0 < C) (px : 0 < X) (hx : Nat.log 2 X = t)
    (hm : 3 ≤ (t+1)^6) (hy : (t+1)^6 ≤ Y) (y : Y^32 ≤ 2^(t/2)) :
    ((omitted F X).card:ℝ) ≤
      (B+4*((t:ℝ)+1)^6)*(2:ℝ)^(t/2) + 64*C*X/((t:ℝ)+1)^4 +
      2*X*penalty ((t+1)^6) Y * (1 + log (((t+1)^6:ℕ):ℝ)) := by
  let M := (t+1)^6
  let L := 2^(t/2)
  have lower : 2^t ≤ X := by rw [← hx]; exact Nat.pow_log_le_self _ px.ne'
  have y1 : Y ≤ L :=
    (show Y ≤ Y^32 by exact Nat.le_self_pow (by decide) _).trans y
  have ym : M ≤ X := hy.trans (y1.trans
    ((Nat.pow_le_pow_right (by decide) (show t/2 ≤ t by omega)).trans lower))
  have z := (card_le_card (outside (F := F) (B := B) (Y := Y) hx)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at z
  have upper : (omitted F X).card ≤
      B+L+M*Y+1 + (losses B t F).card + (rough X M Y).card := z
  have cast : ((omitted F X).card:ℝ) ≤
      B+(L:ℝ)+M*(Y:ℝ)+1 + (losses B t F).card + (rough X M Y).card := by exact_mod_cast upper
  have small : B+(L:ℝ)+M*(Y:ℝ)+1 + M*(Y:ℝ)^32 ≤ ((B:ℝ)+4*M)*L := by
    have lp : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by dsimp [L]; exact Nat.one_le_pow _ _ (by decide))
    have mp : (3:ℝ) ≤ M := by exact_mod_cast hm
    have yy : (Y:ℝ) ≤ L := by exact_mod_cast y1
    have zz : (Y:ℝ)^32 ≤ L := by exact_mod_cast y
    nlinarith [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left yy (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_left zz (Nat.cast_nonneg (α := ℝ) M)]
  have out := rough_bound hm hy ym
  have b := loss_bound h hc lower
  rw [show (2:ℝ)^(t/2) = L by dsimp [L]; rw [Nat.cast_pow,Nat.cast_ofNat],
      show ((t:ℝ)+1)^6 = M by dsimp [M]; push_cast; rfl]
  change ((omitted F X).card:ℝ) ≤
    ((B:ℝ)+4*M)*L + 64*C*X/((t:ℝ)+1)^4 + 2*X*penalty M Y * (1 + log M)
  change ((rough X M Y).card:ℝ) ≤ 2*X*penalty M Y*(1+log M) + M*(Y:ℝ)^32 at out
  linarith only [cast,out,b,small]

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

/-- Polynomial factors are eventually absorbed by a geometric progression. -/
theorem eventually_small (k : ℕ) (a : ℝ) :
    ∃ n : ℕ, ∀ m ≥ n, a*(m:ℝ)^k ≤ (2:ℝ)^m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).const_mul a
  rw [mul_zero] at h
  obtain ⟨n,t⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨n,fun m hm => ?_⟩
  have u : a*((m:ℝ)^k/2^m) < 1 := t m hm
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at u
  exact u.le

theorem log_cost (a : ℝ) :
    ∃ n : ℕ, ∀ u ≥ n, a^2*(1+log (u:ℝ))^6 ≤ (u:ℝ) := by
  obtain ⟨n,event⟩ := eventually_small 6 (a^2*3^6)
  refine ⟨2^(n+1),?_⟩
  intro u hu
  let j := Nat.log 2 u
  have uj : n+1 ≤ j := Nat.le_log_of_pow_le (by decide) hu
  have up : 0 < u := lt_of_lt_of_le (by positivity) hu
  have top : (u:ℝ) ≤ 2^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  have b := log_le_log (show (0:ℝ)<u by exact_mod_cast up) top
  rw [log_pow,Nat.cast_add,Nat.cast_one] at b
  have jo : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have le : 1 + log u ≤ 3*j := by
    have low : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ j+1 by positivity)]
  calc
    _ ≤ a^2*(3*(j:ℝ))^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [log_ge_zero up]) le 6) (sq_nonneg _)
    _ = a^2*3^6*(j:ℝ)^6 := by ring
    _ ≤ 2^j := event j (by omega)
    _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 up.ne'

theorem scales :
    ∃ n : ℕ, ∀ t ≥ n, (t+1)^8 ≤ 2^(t/128) ∧
      ((t:ℝ)+1) ≤ 512 * log ((2:ℝ)^(t/128)) := by
  obtain ⟨n,event⟩ := eventually_small 8 (256^8)
  refine ⟨128*(n+1),?_⟩
  intro t ht
  have le : n+1 ≤ t/128 := by omega
  have up : t+1 ≤ 256*(t/128) := by omega
  constructor
  · refine (Nat.pow_le_pow_left up 8).trans ?_
    rw [mul_pow]
    exact_mod_cast event (t/128) (by omega)
  · rw [log_pow]
    have b : (t:ℝ)+1 ≤ 256*↑(t/128:ℕ) := by exact_mod_cast up
    have e : (0:ℝ) ≤ ↑(t/128:ℕ) := by positivity
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le e]

end PrimeBlocks

namespace PrimeBlocks

open Finset Real

noncomputable def constant (b c : ℝ) :=
  b+4 + 64*c + 2*32*24^2*6*512^2

/-- Combine the three errors on the scale X (1 + log u)^3 / u². -/
theorem simplify_bound {x u b c v z r : ℝ} (hx : 0 ≤ x) (hu : 1 ≤ u)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v) (hz : u ≤ 512*z) (small : u^8*v ≤ x)
    (h : r ≤ (b+4*u^6)*v + 64*c*x/u^4 +
        2*x*(32*(1+4*(6*log u))^2/z^2) * (1+6*log u)) :
    r*u^2 ≤ constant b c*x*(1+log u)^3 := by
  have up : 0 < u := by linarith
  have zp : 0 < z := by linarith
  have l : 0 ≤ log u := log_nonneg hu
  have lp : 1 ≤ (1+log u)^3 := one_le_pow₀ (by linarith)
  have a : (b+4*u^6)*v * u^2 ≤ (b+4)*x := by
    calc
      _ ≤ (b*u^6+4*u^6)*v*u^2 := by
        gcongr
        exact le_mul_of_one_le_right hb (one_le_pow₀ hu)
      _ = (b+4)*(u^8*v) := by ring
      _ ≤ _ := by gcongr
  have bnd : 64*c*x/u^4 * u^2 ≤ 64*c*x := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 2 ≤ 4)) (by positivity)
  have main : 2*x*(32*(1+4*(6*log u))^2/z^2)*(1+6*log u)*u^2 ≤
      (2*32*24^2*6*512^2) * x * (1+log u)^3 := by
    calc
      _ ≤ 2*x*(32*(24*(1+log u))^2/z^2)*(6*(1+log u))*(512*z)^2 := by
        have t1 : 1+4*(6*log u) ≤ 24*(1+log u) := by linarith
        have t2 : 1+6*log u ≤ 6*(1+log u) := by linarith
        gcongr
      _ = _ := by field_simp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    _ ≤ (b+4+64*c)*x + (2*32*24^2*6*512^2) * x * (1+log u)^3 := by
      rw [add_mul,add_mul]
      linarith only [a,bnd,main]
    _ ≤ (b+4+64*c)*x*(1+log u)^3 + (2*32*24^2*6*512^2) * x * (1+log u)^3 :=
      add_le_add (le_mul_of_one_le_right (by positivity) lp) le_rfl
    _ = _ := by unfold constant; ring

theorem squared {x u t a r : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (le : t ≤ u)
    (hr : 0 ≤ r) (h : r*u^2 ≤ a*x*(1+log u)^3)
    (small : a^2 * (1+log u)^6 ≤ u) : r^2*t^3 ≤ x^2 := by
  apply le_of_mul_le_mul_right _ hu
  calc
    _ ≤ r^2*u^3*u := by gcongr
    _ = (r*u^2)^2 := by ring
    _ ≤ (a*x*(1+log u)^3)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = x^2 * (a^2 * (1+log u)^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left small (sq_nonneg x)

theorem sparse {k B : ℕ} {C : ℝ} {F : ℕ → Finset ℕ} (h : Family k B C F) (hc : 0 < C) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (omitted F X).card^2 * (Nat.log 2 X)^3 ≤ X^2 := by
  obtain ⟨n,sc⟩ := scales
  obtain ⟨m,logs⟩ := log_cost (constant B C)
  refine ⟨2^(n+m+3),?_⟩
  intro X big
  have px : 0 < X := lt_of_lt_of_le (by positivity) big
  let t := Nat.log 2 X
  let Y := 2^(t/128)
  have lt : n+m+3 ≤ t := Nat.le_log_of_pow_le (by decide) big
  have po : 1 ≤ t+1 := by omega
  obtain ⟨up,z⟩ := sc t (by omega)
  have hm : 3 ≤ (t+1)^6 := by
    exact (show 3 ≤ t+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have hy : (t+1)^6 ≤ Y := (Nat.pow_le_pow_right po (by decide : 6 ≤ 8)).trans up
  have hy' : Y^32 ≤ 2^(t/2) := by
    dsimp only [Y]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have orig := omitted_bound h hc px (show Nat.log 2 X = t from rfl) hm hy hy'
  have small : (t+1)^8*2^(t/2) ≤ X := by
    refine (Nat.mul_le_mul_right (2^(t/2)) up).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show t/128+t/2 ≤ t by omega)).trans
      (Nat.pow_log_le_self 2 px.ne')
  have cost := logs (t+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at cost
  unfold penalty at orig
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,log_pow,Nat.cast_ofNat] at orig
  have z' : (t:ℝ)+1 ≤ 512 * log Y := by
    dsimp only [Y]
    rwa [Nat.cast_pow,Nat.cast_ofNat]
  have bound := simplify_bound (Nat.cast_nonneg X)
    (show (1:ℝ) ≤ t+1 by simp) (Nat.cast_nonneg B) hc.le
    (show (0:ℝ) ≤ 2^(t/2) by positivity) z' (by exact_mod_cast small) orig
  have out := squared (by positivity) (Nat.cast_nonneg t) (by linarith)
    (Nat.cast_nonneg (omitted F X).card) bound cost
  exact_mod_cast out

end PrimeBlocks

theorem OMA.solution : OMA.R_oeis_a334353_R1_H2_R1.H2 := by
  classical
  intro k B hk
  obtain ⟨C,hC,F,h⟩ := PrimeBlocks.make_family hk B
  obtain ⟨hp,hd,rep⟩ := h.property
  obtain ⟨X₀,bd⟩ := PrimeBlocks.sparse h hC
  refine ⟨F,hp,hd,rep,X₀,?_⟩
  intro X hx
  have e : (@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i)
      (fun _ => Classical.propDecidable _) (Finset.range X)) = PrimeBlocks.omitted F X := by
    ext p
    simp only [Finset.mem_filter,PrimeBlocks.omitted]
  rw [e]
  exact bd X hx
