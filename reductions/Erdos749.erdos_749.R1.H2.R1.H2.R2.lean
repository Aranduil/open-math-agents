import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 749: finite boards with approximate, balanced sums

Source: https://www.erdosproblems.com/749
Parent reduction by @Oceanswave.

A finite board may depend on the horizon, but one board must serve every
dyadic checkpoint up to that horizon. At scale N each successful target
is within C-1 above a sum whose two summands are at least N/(4kC)^2,
rounded down. Thus only a bounded number of recent dyadic blocks need
contribute to coverage. The representation bound still sees all blocks.

The forward construction uses subsequence compactness, thickening by
[0,C) and interpolation. Conversely the square-root prefix estimate
bounds the number of targets lost by excluding unbalanced pairs.
No claim is made that single-scale or upper-density bounds suffice.
-/

namespace OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R2
open AdditiveCombinatorics Finset Filter
open scoped Classical Pointwise Topology

/-- The square of the prefix size is bounded by summing over the
antidiagonals with sum below 2N. -/
theorem prefix_bound (A : Set ℕ) (C : ℕ) (cap : ∀ n, sumRep A n ≤ C) (N : ℕ) :
    ((range N).filter fun n => n ∈ A).card ^ 2 ≤ 2*N*C := by
  let F := (range N).filter fun n => n ∈ A
  let P := fun n : ℕ => (HasAntidiagonal.antidiagonal n).filter fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A
  have sub : F ×ˢ F ⊆ (range (2*N)).biUnion P := by
    intro p h
    obtain ⟨x,y⟩ := mem_product.mp h
    obtain ⟨hx,u⟩ := mem_filter.mp x
    obtain ⟨hy,v⟩ := mem_filter.mp y
    exact mem_biUnion.mpr ⟨p.1+p.2,mem_range.mpr (Nat.add_lt_add
      (mem_range.mp hx) (mem_range.mp hy) |>.trans_le (by omega)),
      mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl,u,v⟩⟩
  have hp (n : ℕ) : (P n).card ≤ C := by
    rw [← show sumRep A n = (P n).card from sumRep_def A n]
    exact cap n
  calc
    _ = (F ×ˢ F).card := by rw [card_product,sq]
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ range (2*N), C := sum_le_sum (fun n _ => hp n)
    _ = _ := by simp

/-- The cost of discarding all representations with a small summand. -/
theorem skew (A : Set ℕ) (C : ℕ) (cap : ∀ n, sumRep A n ≤ C)
    (k D N : ℕ) (hd : (4*k*C)^2 ≤ D) :
    let E := (range N).filter fun n =>
      ∃ x ∈ A, ∃ y ∈ A, x < N/D ∧ x+y = n
    2*k*E.card ≤ N := by
  intro E
  let F := fun M => (range M).filter fun n => n ∈ A
  have h : E ⊆ ((F (N/D)) ×ˢ (F N)).image (fun p => p.1 + p.2) := by
    intro n hn
    obtain ⟨l,x,hx,y,hy,u,rfl⟩ := mem_filter.mp hn
    have := mem_range.mp l
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr u,hx⟩,mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),hy⟩⟩,rfl⟩
  have w : E.card ≤ (F (N/D)).card * (F N).card :=
    (card_le_card h).trans (card_image_le.trans (by rw [card_product]))
  apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
  calc
    _ ≤ (2*k*((F (N/D)).card * (F N).card))^2 := by gcongr
    _ = (2*k)^2 * ((F (N/D)).card^2 * (F N).card^2) := by ring
    _ ≤ (2*k)^2 * ((2*(N/D)*C) * (2*N*C)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (prefix_bound A C cap _) (prefix_bound A C cap _))
    _ = (4*k*C)^2 * (N/D) * N := by ring
    _ ≤ D * (N/D) * N := by gcongr
    _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le N D)

private theorem insert_zero (A : Set ℕ) (C : ℕ) (cap : ∀ n, sumRep A n ≤ C)
    (n : ℕ) : sumRep (insert 0 A) n ≤ C+2 := by
  have h := cap n
  rw [sumRep_def] at h ⊢
  let P := (HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  apply le_trans (b := (insert (0,n) (insert (n,0) P)).card)
  · apply card_le_card
    rintro ⟨x,y⟩ hp
    simp only [mem_filter,HasAntidiagonal.mem_antidiagonal,Set.mem_insert_iff] at hp
    simp only [mem_insert,Prod.mk.injEq,P,mem_filter,HasAntidiagonal.mem_antidiagonal]
    rcases hp with ⟨e,u|u,v|v⟩ <;> simp_all only [add_zero,zero_add] <;> grind
  · have g : P.card ≤ C := h
    exact (card_insert_le ..).trans
      ((Nat.add_le_add_right (card_insert_le ..) 1).trans (by omega))

/-- Thickening by any finite set costs at most its squared cardinality
in the ordered representation bound. -/
theorem thicken (A : Set ℕ) (C : ℕ) (cap : ∀ n, sumRep A n ≤ C)
    (S : Finset ℕ) (n : ℕ) :
    sumRep (A + (↑S : Set ℕ)) n ≤ S.card^2*C := by
  let P := fun m : ℕ => (HasAntidiagonal.antidiagonal m).filter
    (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  let Q := fun d : ℕ × ℕ => (P (n - (d.1+d.2))).image
    (fun p => (p.1+d.1,p.2+d.2))
  rw [sumRep_def]
  apply le_trans (b := ((S ×ˢ S).biUnion Q).card)
  · apply card_le_card
    rintro ⟨x,y⟩ hp
    obtain ⟨e,⟨a,ha,i,hi,rfl⟩,⟨b,hb,j,hj,rfl⟩⟩ := mem_filter.mp hp
    have h := HasAntidiagonal.mem_antidiagonal.mp e
    dsimp only at h
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
      mem_image.mpr ⟨(a,b),mem_filter.mpr
        ⟨HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega),ha,hb⟩,rfl⟩⟩
  · apply card_biUnion_le.trans
    have bd (d : ℕ × ℕ) : (Q d).card ≤ C :=
      card_image_le.trans ((sumRep_def A _).symm.le.trans (cap _))
    exact (sum_le_sum (s := S ×ˢ S) (fun d _ => bd d)).trans (by simp [sq])

private theorem misses (A : Set ℕ) (k N : ℕ) (hk : 1 ≤ k) :
    (k - 1)*N ≤ k*((range N).filter fun n => n ∈ A+A).card ↔
    k*((range N).filter fun n => n ∉ A+A).card ≤ N := by
  have e := card_filter_add_card_filter_not (s := range N) (fun n => n ∈ A+A)
  rw [card_range] at e
  have m := congrArg (fun t => k*t) e
  rw [Nat.mul_add] at m
  have z : (k-1)*N + N = k*N := by
    simpa only [Nat.sub_add_cancel hk,one_mul] using (Nat.add_mul (k-1) 1 N).symm
  omega

private theorem cap_local (A B : Set ℕ) (n : ℕ) (sub : ∀ i ≤ n, i ∈ A → i ∈ B) :
    sumRep A n ≤ sumRep B n := by
  rw [sumRep_def,sumRep_def]
  apply card_le_card
  intro p hp
  obtain ⟨e,x,y⟩ := mem_filter.mp hp
  have := HasAntidiagonal.mem_antidiagonal.mp e
  exact mem_filter.mpr ⟨e,sub _ (by omega) x,sub _ (by omega) y⟩

/-- Use one convergent subsequence of boards. Convergence is eventual
agreement on each finite prefix, including both summands of any test. -/
private theorem compact_boards (k C D L : ℕ)
    (h : ∀ H : ℕ, ∃ F : Finset ℕ, F ⊆ range (2^H) ∧
      (∀ n < 2^H, sumRep (↑F : Set ℕ) n ≤ C) ∧
      (∀ j : ℕ, j ≤ H →
        let N := 2^j
        k * ((range N).filter fun n =>
          ¬ ∃ x ∈ F, ∃ y ∈ F, N/D ≤ x ∧ N/D ≤ y ∧ x+y ≤ n ∧ n < x+y+L).card ≤ N)) :
    ∃ A : Set ℕ, (∀ n, sumRep A n ≤ C) ∧
      (∀ j : ℕ, k * ((range (2^j)).filter fun n =>
      ¬ ∃ x ∈ A, ∃ y ∈ A, x+y ≤ n ∧ n < x+y+L).card ≤ 2^j) := by
  choose F _ caps hits using h
  let b := fun H i => decide (i ∈ F H)
  obtain ⟨a,f,hf,lim⟩ := CompactSpace.tendsto_subseq b
  let A := {i : ℕ | a i = true}
  have same (M : ℕ) : ∃ H ≥ M, ∀ i < M, i ∈ F H ↔ i ∈ A := by
    have e : ∀ᶠ t in atTop, ∀ i ∈ range M, b (f t) i = a i := by
      apply (eventually_all_finset _).mpr
      intro i _
      exact (tendsto_pi_nhds.mp lim i).eventually
        (isOpen_discrete ({a i} : Set Bool) |>.eventually_mem (Set.mem_singleton _))
    obtain ⟨t,ht,he⟩ := ((hf.tendsto_atTop.eventually (eventually_ge_atTop M)).and e).exists
    refine ⟨f t,ht,?_⟩
    intro i hi
    change i ∈ F (f t) ↔ a i = true
    rw [← he i (mem_range.mpr hi)]
    simp [b]
  refine ⟨A,?_,?_⟩
  · intro n
    obtain ⟨H,hh,eq⟩ := same (n+1)
    have h := caps H n (lt_of_lt_of_le (by omega : n < H) (Nat.lt_two_pow_self (n := H)).le)
    exact (cap_local A (↑(F H)) n fun i hi => (eq i (by omega)).mpr).trans h
  · intro j
    obtain ⟨H,hh,eq⟩ := same (2^j)
    apply le_trans _ (hits H j ((Nat.lt_two_pow_self (n := j)).le.trans hh))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro n hn
    obtain ⟨e,miss⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨e,?_⟩
    rintro ⟨x,hx,y,hy,_,_,u,v⟩
    have := mem_range.mp e
    exact miss ⟨x,(eq _ (by omega)).mp hx,y,(eq _ (by omega)).mp hy,u,v⟩

/-- Dyadic tests with additive slack can be converted to exact
coverage at every scale, losing a factor of two in the missing fraction. -/
theorem inflate (k C L : ℕ) (hk : 2 ≤ k) (hl : 1 ≤ L)
    (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ C)
    (hits : (∀ j : ℕ, 2*k * ((range (2^j)).filter fun n =>
      ¬ ∃ x ∈ A, ∃ y ∈ A, x+y ≤ n ∧ n < x+y+L).card ≤ 2^j)) :
    ∃ B : Set ℕ, (∀ n, sumRep B n ≤ L^2*C) ∧
      ∀ N : ℕ, (k-1)*N ≤ k*((range N).filter fun n => n ∈ B+B).card := by
  let B := A + (↑(range L) : Set ℕ)
  refine ⟨B,fun n => by simpa only [card_range] using thicken A C cap (range L) n,?_⟩
  intro N
  rw [misses B k N (by omega)]
  by_cases e : N = 0
  · simp [e]
  let j := Nat.log 2 N + 1
  have u : N < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have v : 2^j ≤ 2*N := by
    unfold j
    rw [pow_succ',mul_le_mul_iff_right₀ (by decide : (0:ℕ) < 2)]
    exact Nat.pow_log_le_self _ e
  let M := ((range N).filter fun n => n ∉ B+B).card
  have w : 2*k*M ≤ 2^j := by
    apply le_trans _ (hits j)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro n hn
    obtain ⟨h,miss⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans u),?_⟩
    rintro ⟨x,hx,y,hy,p,q⟩
    have z : x + (n-(x+y)) ∈ B :=
      ⟨x,hx,_,mem_range.mpr (show n-(x+y) < L by omega),rfl⟩
    have t : y+0 ∈ B := ⟨y,hy,0,mem_range.mpr hl,rfl⟩
    exact miss ⟨_,z,_,t,by dsimp only; omega⟩
  change k*M ≤ N
  rw [mul_assoc] at w
  omega

/-- Convert dyadic approximate coverage into uniform exact coverage. -/
def H1 : Prop := ∀ k C L : ℕ, 2 ≤ k → 1 ≤ L →
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ C) →
  (∀ j : ℕ, 2*k * ((range (2^j)).filter fun n =>
      ¬ ∃ x ∈ A, ∃ y ∈ A, x+y ≤ n ∧ n < x+y+L).card ≤ 2^j) →
  ∃ B : Set ℕ, (∀ n, sumRep B n ≤ L^2*C) ∧
    ∀ N : ℕ, (k-1)*N ≤ k*((range N).filter fun n => n ∈ B+B).card

/-- One finite binary word per horizon. The same constant C controls the
representation cap, additive error and relative lower cutoff at every scale. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ C : ℕ, 1 ≤ C ∧
    ∀ H : ℕ, ∃ F : Finset ℕ, F ⊆ range (2^H) ∧
      (∀ n < 2^H, sumRep (↑F : Set ℕ) n ≤ C) ∧
      (∀ j : ℕ, j ≤ H →
        let N := 2^j
        k * ((range N).filter fun n =>
          ¬ ∃ x ∈ F, ∃ y ∈ F, N/(4*k*C)^2 ≤ x ∧ N/(4*k*C)^2 ≤ y ∧ x+y ≤ n ∧ n < x+y+C).card ≤ N)

theorem H1_holds : H1 := inflate

/-- Necessity holds even with no additive error past the original
starting threshold. A very small summand can account for few targets. -/
theorem necessary (h : OMA.R_Erdos749_erdos_749_R1_H2_R1.H2) : H2 := by
  intro k hk
  obtain ⟨A,c,N₀,cap,lim⟩ := h (2*k) (by omega)
  let C := c + N₀ + 2
  let D := (4*k*C)^2
  have hc : 1 ≤ C := by unfold C; omega
  have hd : C ≤ D := by
    have g : C ≤ 4*k*C := Nat.le_mul_of_pos_left _ (by omega)
    exact g.trans (by unfold D; nlinarith)
  refine ⟨C,hc,?_⟩
  intro H
  let F := (range (2^H)).filter fun x => x ∈ insert 0 A
  refine ⟨F,filter_subset _ _,?_,?_⟩
  · intro n _
    have sub : ∀ i ≤ n, i ∈ (↑F : Set ℕ) → i ∈ insert 0 A :=
      fun _ _ hi => (mem_filter.mp hi).2
    exact (cap_local _ _ n sub).trans ((insert_zero A c cap n).trans (by unfold C; omega))
  intro j hj N
  have nH : N ≤ 2^H := Nat.pow_le_pow_right (by decide) hj
  let M := (range N).filter fun n =>
    ¬ ∃ x ∈ F, ∃ y ∈ F, N/D ≤ x ∧ N/D ≤ y ∧ x+y ≤ n ∧ n < x+y+C
  change k*M.card ≤ N
  by_cases e : N < N₀
  · have eq : M = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨r,miss⟩ := mem_filter.mp hn
      have v := mem_range.mp r
      have u : N/D = 0 := Nat.div_eq_of_lt (by unfold C at hd; omega)
      have z : 0 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),Set.mem_insert 0 _⟩
      exact miss ⟨0,z,0,z,by omega,by omega,by omega,by unfold C; omega⟩
    simp [eq]
  let E := (range N).filter fun n => ∃ x ∈ A, ∃ y ∈ A, x < N/D ∧ x+y = n
  let U := (range N).filter fun n => n ∉ A+A
  have count : 2*k*U.card ≤ N :=
    (misses A (2*k) N (by omega)).mp (lim N (by omega))
  have rare : 2*k*E.card ≤ N :=
    skew A C (fun n => (cap n).trans (by unfold C; omega)) k D N le_rfl
  have sub : M ⊆ U ∪ E := by
    intro n hn
    obtain ⟨r,miss⟩ := mem_filter.mp hn
    refine mem_union.mpr ?_
    by_cases rep : n ∈ A+A
    · right
      obtain ⟨x,hx,y,hy,eq⟩ := rep
      change x+y = n at eq
      have lt := mem_range.mp r
      by_cases a : x < N/D
      · exact mem_filter.mpr ⟨r,x,hx,y,hy,a,eq⟩
      by_cases b : y < N/D
      · exact mem_filter.mpr ⟨r,y,hy,x,hx,b,by omega⟩
      have fx : x ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),Set.mem_insert_of_mem _ hx⟩
      have fy : y ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),Set.mem_insert_of_mem _ hy⟩
      exact False.elim (miss ⟨x,fx,y,fy,by omega,by omega,eq.le,by omega⟩)
    · exact Or.inl (mem_filter.mpr ⟨r,rep⟩)
  have u := Nat.mul_le_mul_left k ((card_le_card sub).trans (card_union_le U E))
  rw [mul_add] at u
  rw [mul_assoc] at count rare
  omega

theorem main : H1 → H2 → OMA.R_Erdos749_erdos_749_R1_H2_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨C,hc,boards⟩ := h₂ (2*k) (by omega)
  obtain ⟨A,cap,hits⟩ := compact_boards (2*k) C ((4*(2*k)*C)^2) C boards
  obtain ⟨B,g,f⟩ := h₁ k C C hk hc A cap hits
  exact ⟨B,C^2*C,0,g,fun N _ => f N⟩

end OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R2
