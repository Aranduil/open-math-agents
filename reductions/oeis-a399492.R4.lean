import OMAStatements.S_oeis_a399492

-- Credit: @inho6019-star
/-!
# Sparse capture at shared dyadic checkpoints for the step-echo sequence

The first hypothesis is the quadratic lifetime count proposed and argued
by @Mikurox in board note #3240401. No effective witnessing time is
assumed. The second compares that lifetime supply with the full prefix
difference table at one common first crossing per scale. An arbitrarily
small fraction of widths may be exceptional, and the comparison constant
may depend on that fraction. Neither hypothesis is proved here.

The sequence identities, injection of adjacent gap pairs and short-distance
counting estimate are based on @masmt555 (PR #124713). Our use of these
estimates is to absorb the exceptional widths at the shared checkpoint.
-/
open Finset Filter OMA.S_oeis_a399492
open scoped Asymptotics
namespace OMA.R_oeis_a399492_R4

/-- Quadratic lifetime mass of directed adjacent gap pairs with small sum:
at each scale a finite prefix suffices, with no deadline. -/
def H1 : Prop :=
  let g (i : ℕ) := a (i+1) - a i
  ∃ C : ℕ, ∀ x : ℕ, ∃ N : ℕ,
    x^2 ≤ C * (1 + ((range N).filter fun i => g i + g (i+1) ≤ x).card)

/-- At the first crossing of a dyadic height, the full prefix difference
table controls adjacent-pair counts at every horizon, apart from at most
one width in L. A and the starting scale may depend on L, not on the
height, checkpoint, or horizon. -/
def H2 : Prop :=
  let g (i : ℕ) := a (i+1) - a i
  let D (N r : ℕ) := ((range N).filter fun i => g i + g (i+1) = r).card
  let R (t r : ℕ) := (((range (t+1)) ×ˢ (range (t+1))).filter
    fun z : ℕ×ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = r).card
  ∀ L : ℕ, 0 < L → ∃ A J : ℕ, ∀ j ≥ J, ∀ t : ℕ,
    2^j ≤ g t → (∀ s < t, g s < 2^j) → ∀ N : ℕ,
      L * ((range (2^j+1)).filter fun r => A*(1+R t r) < D N r).card ≤ 2^j

section
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4200 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399492.main := by
  classical
  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have mono : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  have sum_width (i m : ℕ) :
      (∑ t ∈ Ico i (i+m), (gap t+gap (t+1)))+a i+a (i+1)=a (i+m)+a (i+m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega)]
      simp only [Nat.succ_eq_add_one] at *
      have h := add_gap (i+m)
      have h' := add_gap (i+m+1)
      omega

  let windows (N D r : ℕ) : Finset ℕ :=
    (range N).filter fun i => i+2*r+1<N ∧ a (i+2*r+1)≤a i+D

  /- A window of 2r+1 steps and length at most D contains at least r
  starting points of consecutive-gap pairs of total width at most H. -/
  have many_small {i r H D : ℕ} (large : 2*D<r*H) (short : a (i+2*r+1)≤a i+D) :
      r ≤ ((Ico i (i+2*r)).filter fun t => gap t+gap (t+1)≤H).card := by
    let S := Ico i (i+2*r)
    let bad := S.filter fun t => ¬gap t+gap (t+1)≤H
    have smallSum : (∑ t ∈ S, (gap t+gap (t+1)))≤2*D := by
      have tot := sum_width i (2*r)
      have mid := (advance (i+2*r)).le
      have start := (advance i).le
      dsimp [S]
      omega
    have total : bad.card*H ≤ ∑ t ∈ S, (gap t+gap (t+1)) := by
      calc
        _ = ∑ _t ∈ bad, H := by simp
        _ ≤ ∑ t ∈ bad, (gap t+gap (t+1)) := by
          apply sum_le_sum
          intro t ht
          exact Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp ht).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    have br : bad.card<r := by
      by_contra! h
      exact (not_lt_of_ge (by exact (Nat.mul_le_mul_right H h).trans (total.trans smallSum))) large
    have split := card_filter_add_card_filter_not (s:=S) (fun t => gap t+gap (t+1)≤H)
    change _+bad.card=S.card at split
    change r ≤ (S.filter fun t => gap t+gap (t+1)≤H).card
    have cardS : S.card=2*r := by simp [S]
    omega

  /- Each ordered adjacent-gap pair occurs at most once, so there are only
  quadratically many possible short pairs in the entire prefix. -/
  have small_pair_count (N H : ℕ) :
      ((range N).filter fun t => gap t+gap (t+1)≤H).card ≤ (H+1)^2 := by
    let box := range (H+1) ×ˢ range (H+1)
    have ho : box.card=(H+1)^2 := by simp [box,pow_two]
    rw [←ho]
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ no_repeat.injOn
    intro i hi
    have := (mem_filter.mp hi).2
    change (gap i,gap (i+1)) ∈ range (H+1) ×ˢ range (H+1)
    simpa only [mem_product,mem_range] using (show gap i<H+1 ∧ gap (i+1)<H+1 by omega)

  /- Count short spans of a given index length over all start positions.
  A fixed adjacent gap pair lies in at most 2r of the windows. -/
  have window_count {N D r H : ℕ} (rp : 0<r) (large : 2*D<r*H) :
      (windows N D r).card ≤ 2*(H+1)^2 := by
    let S := windows N D r
    let B := (range N).filter fun t => gap t+gap (t+1)≤H
    let rel (i t : ℕ) : Prop := i≤t ∧ t < i+2*r
    let : DecidableRel rel := fun i t => inferInstanceAs (Decidable (i≤t ∧ t < i+2*r))
    have low (i : ℕ) (hi : i∈S) : r ≤ (B.bipartiteAbove rel i).card := by
      obtain ⟨endpt,dist⟩ := (mem_filter.mp hi).2
      apply (many_small large dist).trans
      apply card_le_card
      intro t ht
      obtain ⟨hm,hs⟩ := mem_filter.mp ht
      obtain ⟨lo,up⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩,lo,up⟩
    have high (t : ℕ) (_ht : t∈B) : (S.bipartiteBelow rel t).card ≤2*r := by
      apply (card_le_card (t:=Ico (t+1-2*r) (t+1)) ?_).trans
      · rw [Nat.card_Ico]; omega
      · intro i hi
        obtain ⟨lo,up⟩ := (mem_filter.mp hi).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have q := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (s:=S) (t:=B) (m:=r) (n:=2*r) rel low high
    change S.card*r≤B.card*(2*r) at q
    have bd := small_pair_count N H
    change B.card≤(H+1)^2 at bd
    apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
    calc
      _ ≤ B.card*(2*r) := q
      _ ≤ (H+1)^2*(2*r) := Nat.mul_le_mul_right _ bd
      _ = _ := by ring

  have window_moment (N D r : ℕ) (rp : 0<r) :
      (windows N D r).card*r^2 ≤ 32*D^2 := by
    by_cases non : (windows N D r).Nonempty
    · obtain ⟨i,hi⟩ := non
      have short : a (i+2*r+1)≤a i+D := (mem_filter.mp hi).2.2
      have dist : ∀ m : ℕ, a i+m≤a (i+m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have p := advance (i+m)
          change a i+m+1 ≤ a (i+m+1)
          omega
      have small : r≤D := by have h := dist (2*r+1); simp only [←Nat.add_assoc] at h; omega
      let H := 2*D/r+1
      have lb : 2*D<r*H := Nat.lt_mul_div_succ _ rp
      have c := window_count (N:=N) rp lb
      have ub : (H+1)*r≤4*D := by
        have hr := Nat.div_mul_le_self (2*D) r
        dsimp [H]
        nlinarith
      calc
        _ ≤ 2*(H+1)^2*r^2 := Nat.mul_le_mul_right _ c
        _ = 2*((H+1)*r)^2 := by ring
        _ ≤ 2*(4*D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp

  /- Summing the inverse-square bound by telescoping at an arbitrary cutoff.
  This avoids taking a maximum over the spans of individual windows. -/
  have window_tail (N D b m : ℕ) (bp : 0<b) :
      (∑ r ∈ Ico b (b+m), ((windows N D r).card:ℝ)) ≤
        64*(D:ℝ)^2*(1/b-1/(b+m:ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let r := b+m
      have rp : 0<r := by dsimp [r]; omega
      have rpos : (0:ℝ)<r := by exact_mod_cast rp
      have one : (1:ℝ)≤r := by exact_mod_cast rp
      have moment : ((windows N D r).card:ℝ)*(r:ℝ)^2 ≤32*(D:ℝ)^2 := by exact_mod_cast window_moment N D r rp
      have num : ((windows N D r).card:ℝ)*((r:ℝ)*(r+1)) ≤64*(D:ℝ)^2 := by
        have bb : (r:ℝ)*(r+1)≤2*(r:ℝ)^2 := by nlinarith [mul_nonneg rpos.le (sub_nonneg.mpr one)]
        nlinarith [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (windows N D r).card)]
      have inv : 1/(r:ℝ)-1/((r:ℝ)+1) = 1/((r:ℝ)*(r+1)) := by field_simp; ring
      have add : ((windows N D r).card:ℝ) ≤64*(D:ℝ)^2*(1/(r:ℝ)-1/((r:ℝ)+1)) := by
        rw [inv,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
        exact num
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega),Nat.cast_succ]
      change _ + ((windows N D r).card:ℝ) ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/((r:ℝ)+1))
      change _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/(r:ℝ)) at ih
      linarith

  let closePairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    ((range N) ×ˢ (range N)).filter fun z => z.1<z.2 ∧ a z.2≤a z.1+D

  have all_short (N D : ℕ) :
      (closePairs N D).card ≤ 2 * ∑ r ∈ range N, (windows N D r).card := by
    let target := (range N).sigma (fun r => windows N D r ×ˢ range 2)
    let encode (z : ℕ×ℕ) : Σ _ : ℕ, ℕ×ℕ :=
      ⟨(z.2-z.1-1)/2,z.1,(z.2-z.1-1)%2⟩
    have tc : target.card=2*∑ r ∈ range N, (windows N D r).card := by
      simp [target,Finset.mul_sum,mul_comm]
    rw [←tc]
    apply card_le_card_of_injOn encode
    · rintro ⟨i,j⟩ h
      obtain ⟨hm,ij,short⟩ := mem_filter.mp h
      obtain ⟨ii,jj⟩ := mem_product.mp hm
      have iN := mem_range.mp ii
      have jN := mem_range.mp jj
      change i<j at ij
      change a j≤a i+D at short
      change i<N at iN
      change j<N at jN
      have si : i+2*((j-i-1)/2)+1≤j := by omega
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr (show (j-i-1)/2<N by omega),mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨ii,si.trans_lt jN,(mono.monotone si).trans short⟩
      · exact mem_range.mpr (Nat.mod_lt _ (by decide : 0<2))
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' eq
      have s1 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.1) eq
      have s2 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.1) eq
      have s3 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.2) eq
      change (j-i-1)/2=(j'-i'-1)/2 at s1
      change i=i' at s2
      change (j-i-1)%2=(j'-i'-1)%2 at s3
      have lt : i<j := (mem_filter.mp h).2.1
      have lt' : i'<j' := (mem_filter.mp h').2.1
      congr 1
      omega

  /- Among the first L² vertices there are at most 130 b L² pairs at
  distance at most bL. This counts all positions, including nonconsecutive
  ones, and uses only the uniqueness of ordered consecutive-gap pairs. -/
  have short_distance_bound {N D L b : ℕ} (bp : 0<b) (smallN : N≤L^2)
      (smallD : D≤L*b) : (closePairs N D).card≤130*b*L^2 := by
    have head : ∑ r ∈ range b, ((windows N D r).card:ℝ) ≤ (b:ℝ)*N := by
      calc
        _ ≤ ∑ _r ∈ range b, (N:ℝ) := by
          apply sum_le_sum
          intro r _
          exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq (card_range N) :
            (windows N D r).card≤N)
        _ = _ := by simp
    have tail := window_tail N D b N bp
    have bpR : (0:ℝ)<b := by exact_mod_cast bp
    have d : (D:ℝ)≤L*b := by exact_mod_cast smallD
    have n : (N:ℝ)≤(L:ℝ)^2 := by exact_mod_cast smallN
    have top : 64*(D:ℝ)^2*(1/(b:ℝ)-1/(b+N:ℕ)) ≤ 64*(b:ℝ)*(L:ℝ)^2 := by
      calc
        _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ 64*((L:ℝ)*b)^2*(1/(b:ℝ)) := by gcongr
        _ = _ := by field_simp
    have all : ∑ r ∈ range N, ((windows N D r).card:ℝ) ≤65*(b:ℝ)*(L:ℝ)^2 := by
      have sub := sum_le_sum_of_subset_of_nonneg (f:=fun r => ((windows N D r).card:ℝ))
        (range_mono (show N≤b+N by omega)) (by intros; positivity)
      rw [←sum_range_add_sum_Ico (f:=fun r => ((windows N D r).card:ℝ)) (by omega : b≤b+N)] at sub
      linarith [tail.trans top,mul_le_mul_of_nonneg_left n bpR.le]
    have ac : ((closePairs N D).card:ℝ) ≤2*∑ r ∈ range N, ((windows N D r).card:ℝ) :=
      by exact_mod_cast all_short N D
    exact_mod_cast (show ((closePairs N D).card:ℝ) ≤130*(b:ℝ)*(L:ℝ)^2 by linarith)

  have first (i Y : ℕ) (hi : Y ≤ gap i) :
      ∃ t ≤ i, Y ≤ gap t ∧ ∀ s < t, gap s < Y := by
    have ex : ∃ t, Y ≤ gap t := ⟨i,hi⟩
    exact ⟨Nat.find ex,Nat.find_min' ex hi,Nat.find_spec ex,
      fun s hs => Nat.lt_of_not_ge (Nat.find_min ex hs)⟩
  rintro ⟨C,hC⟩ capture
  obtain ⟨A,J,hA⟩ := capture (2*C+2) (by omega)
  let K := 2*C*(A+1)
  have heat (j : ℕ) (hj : J ≤ j) (t : ℕ) (ht : 2^j ≤ gap t)
      (early : ∀ s < t, gap s < 2^j) :
      (2^j)^2 ≤ K*(2^j+1+(closePairs (t+1) (2^j)).card) := by
    let Y := 2^j
    obtain ⟨N,hN⟩ := hC Y
    let V := range (Y+1)
    let D (r : ℕ) := ((range N).filter fun i => gap i + gap (i+1) = r).card
    let R (r : ℕ) := (pairs t r).card
    let bad (r : ℕ) := A*(1+R r) < D r
    let E := V.filter bad
    let G := V.filter fun r => ¬bad r
    have sparse : (2*C+2)*E.card ≤ Y := hA j hj t ht early N
    have mass : Y^2 ≤ C*(1 + ∑ r ∈ V, D r) := by
      have key := sum_card_fiberwise_eq_card_filter (range N) V (fun i => gap i + gap (i+1))
      change Y^2 ≤ C*(1 + ∑ r ∈ V, ((range N).filter fun i => gap i + gap (i+1) = r).card)
      rw [key]
      simpa only [V,mem_range,Nat.lt_succ_iff] using
        (show Y^2 ≤ C*(1+((range N).filter fun i => gap i+gap (i+1) ≤ Y).card) from hN)
    have capacity (r : ℕ) : D r ≤ r := by
      conv_rhs => rw [← card_range r]
      apply card_le_card_of_injOn gap
      · intro i hi
        have w := (mem_filter.mp hi).2
        have positive : 0 < gap (i+1) := by dsimp [gap]; have := advance (i+1); omega
        exact mem_range.mpr (by omega)
      · intro i hi k hk eq
        have e := (mem_filter.mp hi).2
        have e' := (mem_filter.mp hk).2
        apply no_repeat
        exact Prod.ext eq (show gap (i+1) = gap (k+1) by omega)
    have costE : ∑ r ∈ E, D r ≤ E.card*Y := by
      calc
        _ ≤ ∑ _r ∈ E, Y := sum_le_sum fun r hr => (capacity r).trans (by
          have e := mem_range.mp (mem_filter.mp hr).1
          omega)
        _ = E.card*Y := by simp
    have allR : ∑ r ∈ V, R r = (closePairs (t+1) Y).card := by
      let S := ((range (t+1)) ×ˢ (range (t+1))).filter fun z : ℕ×ℕ => z.1 < z.2
      let d := fun z : ℕ×ℕ => a z.2 - a z.1
      have rows (r : ℕ) : S.filter (fun z => d z = r) = pairs t r := by
        ext z
        simp [S,pairs,d,and_assoc]
      simp_rw [R,← rows]
      rw [sum_card_fiberwise_eq_card_filter]
      apply congrArg Finset.card
      ext z
      simp [S,d,V,closePairs,and_assoc]; omega
    have costG : ∑ r ∈ G, D r ≤ A*(Y+1+(closePairs (t+1) Y).card) := by
      calc
        _ ≤ ∑ r ∈ G, A*(1+R r) := sum_le_sum fun r hr =>
          Nat.le_of_not_gt (mem_filter.mp hr).2
        _ ≤ ∑ r ∈ V, A*(1+R r) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
        _ = _ := by rw [← Finset.mul_sum,sum_add_distrib,allR]; simp [V]
    have split : (∑ r ∈ E, D r) + (∑ r ∈ G, D r) = ∑ r ∈ V, D r :=
      sum_filter_add_sum_filter_not V bad D
    let W := Y+1+(closePairs (t+1) Y).card
    have comb : 1+∑ r ∈ V, D r ≤ E.card*Y+(A+1)*W := by
      change (∑ r ∈ G, D r) ≤ A*W at costG
      have w : 1 ≤ W := by dsimp [W]; omega
      nlinarith only [split,costE,costG,w]
    have m := mass.trans (Nat.mul_le_mul_left C comb)
    have s := Nat.mul_le_mul_right Y sparse
    change Y^2 ≤ K*W
    dsimp [K]
    nlinarith only [m,s,Nat.zero_le (E.card*Y)]

  let B := 528*K + 2 ^ J + 2
  have each (i n : ℕ) (hin : i < n) : gap i ≤ B*(n.sqrt+1) := by
    have pos : 0 < gap i := by dsimp [gap]; have := advance i; omega
    let j := (gap i).log2
    obtain ⟨lo,up⟩ := (Nat.log2_eq_iff (ne_of_gt pos)).mp (rfl : (gap i).log2 = j)
    change gap i < 2^(j+1) at up
    let L := n.sqrt+1
    have lp : 0 < L := by dsimp [L]; omega
    have hn : n ≤ L^2 := (Nat.lt_succ_sqrt' n).le
    change gap i ≤ B*L
    by_cases hs : J ≤ j
    · obtain ⟨t,ti,ht,et⟩ := first i (2^j) lo
      let Y := 2^j
      have yp : 0 < Y := pow_pos (by decide) _
      have hy : Y^2 ≤ K*(Y+1+(closePairs (t+1) Y).card) := heat j hs t ht et
      let b := Y/L+1
      have byL : Y ≤ L*b := by
        dsimp [b]
        have h := Nat.mod_lt Y lp
        have e := Nat.mod_add_div Y L
        rw [Nat.mul_add,Nat.mul_one]; omega
      have small := short_distance_bound (N:=t+1) (D:=Y) (L:=L) (b:=b) (Nat.zero_lt_succ (Y/L))
        ((show t+1 ≤ n by omega).trans hn) byL
      have bl : b*L ≤ Y+L := by
        dsimp [b]; rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self Y L) _
      have bd : (closePairs (t+1) Y).card ≤ 130*((Y+L)*L) := small.trans <| by
        calc
          130*b*L^2 = 130*((b*L)*L) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bl)
      have yb : Y ≤ (264*K+1)*L := by
        by_cases yl : Y ≤ L
        · exact yl.trans (by nlinarith)
        · have ll : Y*L ≥ Y := by simpa using Nat.mul_le_mul_left Y (show 1 ≤ L by omega)
          have u : Y+1+(closePairs (t+1) Y).card ≤ 264*(Y*L) := by
            have twice := Nat.mul_le_mul_right L (show Y+L ≤ 2*Y by omega)
            nlinarith only [bd,twice,ll,yp]
          have v := hy.trans (Nat.mul_le_mul_left K u)
          have eq : Y*(264*K*L) = K*(264*(Y*L)) := by ring
          rw [←eq,Nat.pow_two] at v
          have w := Nat.le_of_mul_le_mul_left v yp
          nlinarith only [w,Nat.zero_le L]
      rw [pow_succ] at up
      change gap i < Y*2 at up
      dsimp [B]
      nlinarith only [up,yb,Nat.zero_le ((2^J)*L)]
    · have u := up.le.trans (Nat.pow_le_pow_right (by decide) (by omega : j+1 ≤ J))
      exact u.trans (by dsimp [B]; nlinarith [Nat.mul_le_mul_left (2^J) (show 1 ≤ L by omega)])
  have telescope (n : ℕ) : ∑ i ∈ range n, gap i = a n := by
    induction n with
    | zero => decide
    | succ n ih => rw [sum_range_succ,ih,add_gap]
  refine Asymptotics.IsBigO.of_bound (2*(B:ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h : a n ≤ n*(B*(n.sqrt+1)) := by
    rw [←telescope]; simpa using sum_le_sum (s:=range n) (g:=fun _ => B*(n.sqrt+1))
      (fun i hi => each i n (mem_range.mp hi))
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (n:ℝ) ^ (3/2:ℝ) = (n:ℝ)*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg (α := ℝ) n)] <;> norm_num
  have hs : (1:ℝ) ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hnR
  have hNS : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    have sq : ((n.sqrt : ℝ)^2) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
    simpa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) n.sqrt)] using Real.sqrt_le_sqrt sq
  have hb : (a n:ℝ) ≤ n*((B:ℝ)*((n.sqrt:ℝ)+1)) := by exact_mod_cast h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),hr]
  have hh := mul_le_mul_of_nonneg_left (show (n.sqrt:ℝ)+1 ≤ 2*Real.sqrt n by linarith)
    (show 0 ≤ (n:ℝ)*(B:ℝ) by positivity)
  nlinarith only [hb,hh]
end

end OMA.R_oeis_a399492_R4
