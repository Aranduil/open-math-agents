import OMAReductions.R_oeis_a110081_R2

-- Step oeis-a110081.R2.H1: hypothesis H1 of reduction oeis-a110081.R2
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a110081 Finset

private def digit (k : ℕ) (d : ℤ) : Prop := d = 0 ∨ d = 1 ∨ d = -(k : ℤ)

private def expandable (k : ℕ) (c : ℤ) : Prop :=
  ∃ ds : List ℤ, (∀ d ∈ ds, digit k d) ∧
    ds.foldr (fun d acc => d + 3 * acc) 0 = c

private def covers (k : ℕ) (S : Finset ℤ) : Prop :=
  ∀ z : ℤ, ∃ s ∈ S, expandable k (z-s)

private lemma peel {k : ℕ} {c : ℤ} (h : expandable k c) :
    ∃ d b : ℤ, digit k d ∧ expandable k b ∧ c = d+3*b := by
  obtain ⟨ds,hd,rfl⟩ := h
  cases ds with
  | nil =>
    exact ⟨0,0,Or.inl rfl,⟨[],by simp⟩,by simp⟩
  | cons d ds =>
    exact ⟨d,_,hd d (by simp),⟨ds,fun e he => hd e (by simp [he]),rfl⟩,rfl⟩

private def pairs (k : ℕ) (S : Finset ℤ) : Finset (ℤ × ℤ) :=
  S ×ˢ {0, 1, -(k : ℤ)}

private def sums (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  (pairs k S).image (fun p => p.1+p.2)

private def quotient (k : ℕ) (S : Finset ℤ) (r : ℤ) : Finset ℤ :=
  ((sums k S).filter fun z => z%3 = r).image (fun z => z/3)

private lemma pair_mem {k : ℕ} {S : Finset ℤ} {s d : ℤ}
    (hs : s ∈ S) (hd : digit k d) : (s,d) ∈ pairs k S :=
  mem_product.mpr ⟨hs,by simpa [digit] using hd⟩

private lemma q_mem {k : ℕ} {S : Finset ℤ} {s d r : ℤ}
    (hs : s ∈ S) (hd : digit k d) (hr : (s+d)%3 = r) :
    (s+d)/3 ∈ quotient k S r := by
  apply mem_image.mpr
  exact ⟨s+d,mem_filter.mpr ⟨mem_image.mpr ⟨(s,d),pair_mem hs hd,rfl⟩,hr⟩,rfl⟩

private lemma q_cover {k : ℕ} {S : Finset ℤ} (h : covers k S) (r : ℤ)
    (h0 : 0 ≤ r) (h3 : r < 3) : covers k (quotient k S r) := by
  intro z
  obtain ⟨s,hs,hc⟩ := h (3*z+r)
  obtain ⟨d,b,hd,hb,e⟩ := peel hc
  exact ⟨_,q_mem hs hd (by omega),by rwa [show z-(s+d)/3 = b by omega]⟩

/-- Each of the three residue classes gives a cover. In a smallest
cover equality is forced in every count, even before taking residues. -/
private lemma counts {k : ℕ} {S : Finset ℤ} (hk : 1 ≤ k) (h : covers k S)
    (mn : ∀ U : Finset ℤ, covers k U → S.card ≤ U.card) :
    Set.InjOn (fun p : ℤ × ℤ => p.1+p.2) ↑(pairs k S) ∧
    ∀ r : ℤ, 0 ≤ r → r < 3 → (quotient k S r).card = S.card := by
  let F := fun r : ℤ => ((sums k S).filter fun z => z%3 = r).card
  have lower : ∀ r : ℤ, 0 ≤ r → r < 3 →
      S.card ≤ (quotient k S r).card ∧ (quotient k S r).card ≤ F r :=
    fun r h₀ h₃ => ⟨mn _ (q_cover h r h₀ h₃),card_image_le⟩
  have l₀ := lower 0 (by decide) (by decide)
  have l₁ := lower 1 (by decide) (by decide)
  have l₂ := lower 2 (by decide) (by decide)
  have total : F 0 + (F 1 + F 2) ≤ (sums k S).card := by
    calc
      _ = ∑ j ∈ ({0,1,2} : Finset ℤ), F j := by simp
      _ ≤ _ := by
        unfold F
        rw [sum_card_fiberwise_eq_card_filter (sums k S) _ (fun z => z%3)]
        exact card_filter_le _ _
  have n : (pairs k S).card = S.card*3 := by
    unfold pairs
    rw [card_product,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · simp; omega
    · simp; omega
  have q : (sums k S).card ≤ (pairs k S).card := card_image_le
  constructor
  · apply card_image_iff.mp
    change (sums k S).card = (pairs k S).card
    omega
  · intro r a b
    interval_cases r <;> omega

/-- Offsets at positive distance would give a closer pair in a
smallest cover. Adding only 0 or 1 suffices to align their residues. -/
private lemma unique_offset {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∀ S : Finset ℤ, covers k S → (∀ U : Finset ℤ, covers k U → S.card ≤ U.card) →
    ∀ a ∈ S, ∀ b ∈ S, a < b → b-a = (m : ℤ) → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S h mn a ha b hb ab diff
    obtain ⟨inj,eq⟩ := counts hk h mn
    have align : ∃ d e : ℤ, (d = 0 ∨ d = 1) ∧ (e = 0 ∨ e = 1) ∧ (a+d)%3 = (b+e)%3 := by
      by_cases z : (b-a)%3 = 0
      · exact ⟨0,0,by simp,by simp,by omega⟩
      by_cases o : (b-a)%3 = 1
      · exact ⟨1,0,by simp,by simp,by omega⟩
      exact ⟨0,1,by simp,by simp,by omega⟩
    obtain ⟨d,e,hd,he,res⟩ := align
    have d' : digit k d := by unfold digit;tauto
    have e' : digit k e := by unfold digit;tauto
    have ne : a+d ≠ b+e := by
      intro same
      have pr := inj (pair_mem ha d') (pair_mem hb e') same
      exact ab.ne (congrArg Prod.fst pr)
    have l : (a+d)/3 < (b+e)/3 := by omega
    have r₀ : 0 ≤ (b+e)%3 := by omega
    have r₃ : (b+e)%3 < 3 := by omega
    exact ih ((b+e)/3-(a+d)/3).toNat (by omega) _ (q_cover h _ r₀ r₃)
      (by rw [eq _ r₀ r₃];exact mn)
      _ (q_mem ha d' res) _ (q_mem hb e' rfl) l (by omega)

private lemma full {k : ℕ} (hk : 1 ≤ k) (ex : ∃ S : Finset ℤ, covers k S) :
    ∀ z, expandable k z := by
  classical
  have sizes : ∃ m, ∃ S : Finset ℤ, covers k S ∧ S.card = m := by
    obtain ⟨S,h⟩ := ex
    exact ⟨_,S,h,rfl⟩
  obtain ⟨S,h,e⟩ := Nat.find_spec sizes
  have mn : ∀ U : Finset ℤ, covers k U → S.card ≤ U.card := by
    intro U hu
    rw [e]
    exact Nat.find_min' sizes ⟨U,hu,rfl⟩
  intro z
  obtain ⟨a,ha,_⟩ := h 0
  obtain ⟨b,hb,f⟩ := h (z+a)
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (unique_offset hk (b-a).toNat S h mn a ha b hb ab (by omega)).elim
  · simpa [ab] using f
  · exact (unique_offset hk (a-b).toNat S h mn b hb a ha ab (by omega)).elim

/-- The sum over nonnegative powers of three is a finite word, with
the latest digit at the front of the list. -/
private lemma integer_part {k : ℕ} {e : ℕ → ℤ} (he : ∀ i, digit k (e i)) (N : ℕ) :
    ∃ c : ℤ, expandable k c ∧
      ∑ i ∈ range N, (e i : ℝ)*3^((N : ℤ)-1-i) = (c : ℝ) := by
  induction N with
  | zero => exact ⟨0,⟨[],by simp⟩,by simp⟩
  | succ N ih =>
    obtain ⟨c,⟨ds,hd,hc⟩,sum⟩ := ih
    refine ⟨e N + 3*c,⟨e N :: ds,?_,?_⟩,?_⟩
    · intro d h
      rcases List.mem_cons.mp h with rfl|h
      · exact he N
      · exact hd d h
    · simp [List.foldr,hc]
    rw [sum_range_succ]
    push_cast
    rw [show (N : ℤ)+1-1-N = 0 by omega,zpow_zero]
    have aux : ∀ i : ℕ, (e i : ℝ)*3^((N : ℤ)+1-1-i) =
        (e i : ℝ)*3^((N : ℤ)-1-i)*3 := by
      intro i
      rw [show (N : ℤ)+1-1-i = ((N : ℤ)-1-i)+1 by omega,zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
      norm_num
      ring
    simp_rw [aux]
    rw [← sum_mul,sum]
    ring

/-- The fractional part lies within k/2 of zero. A finite collection
of integer translates of the finite expansions therefore covers ℤ. -/
private lemma finite_cover {k : ℕ} (h : IsTerm k) : ∃ S : Finset ℤ, covers k S := by
  obtain ⟨hk,h⟩ := h
  refine ⟨Icc (-(k : ℤ)) k,?_⟩
  intro z
  obtain ⟨N,e,he,hs⟩ := h (z : ℝ)
  obtain ⟨c,hc,eq⟩ := integer_part (k := k) (e := e) he N
  refine ⟨z-c,mem_Icc.mpr ?_,by simpa using hc⟩
  have tail := (hasSum_nat_add_iff' N).mpr hs
  rw [eq] at tail
  have geo := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
    (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_left ((k : ℝ)/3)
  have bound : ‖(z : ℝ)-c‖ ≤ (k : ℝ)/3*(1-(3:ℝ)⁻¹)⁻¹ := by
    apply tail.norm_le_of_bounded geo
    intro i
    have a : ‖(e (i+N) : ℝ)‖ ≤ (k : ℝ) := by
      rw [Real.norm_eq_abs]
      rcases he (i+N) with hd|hd|hd
      · simp [hd]
      · simp [hd,hk]
      · simp [hd]
    have pow : (3 : ℝ)^((N : ℤ)-1-((i+N : ℕ) : ℤ)) = (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹^i := by
      rw [show (N : ℤ)-1-((i+N : ℕ) : ℤ) = -(1:ℤ) + -(i:ℤ) by omega,
        zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),zpow_neg,zpow_neg,zpow_one,zpow_natCast,inv_pow]
    rw [norm_mul,pow,Real.norm_eq_abs ((3:ℝ)⁻¹*(3:ℝ)⁻¹^i),abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (3:ℝ)⁻¹*(3:ℝ)⁻¹^i)).trans_eq (by ring)
  rw [Real.norm_eq_abs] at bound
  have b : |(z:ℝ)-c| ≤ (k : ℝ) := bound.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact_mod_cast abs_le.mp b

/-- The last digit of 2 forces the third residue. For even k, the
positive integer k/2 would require itself as its own shorter tail. -/
private lemma residue {k : ℕ} (_hk : 1 ≤ k) (h : ∀ z, expandable k z) : k%6 = 1 := by
  obtain ⟨d,b,hd,_,e⟩ := peel (h 2)
  unfold digit at hd
  have r : k%3 = 1 := by omega
  by_contra bad
  let t : ℤ := (k : ℤ)/2
  have eq : k = 2*t := by unfold t;omega
  have no : ∀ ds : List ℤ, (∀ u ∈ ds, digit k u) →
      ds.foldr (fun u c => u+3*c) 0 ≠ t := by
    intro ds
    induction ds with
    | nil =>
      intro _
      change (0 : ℤ) ≠ t
      omega
    | cons u ds ih =>
      intro hu he
      have di : u = 0 ∨ u = 1 ∨ u = -(k : ℤ) := hu u (by simp)
      rw [List.foldr_cons] at he
      apply ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      omega
  obtain ⟨ds,hd',he⟩ := h t
  exact no ds hd' he

theorem OMA.solution : OMA.R_oeis_a110081_R2.H1 := by
  intro k hk h
  have f := full hk (finite_cover h)
  exact ⟨residue hk f,f⟩
