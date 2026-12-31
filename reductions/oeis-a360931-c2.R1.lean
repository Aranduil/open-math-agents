import OMAStatements.S_oeis_a360931_c2

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A360931
-- The power-of-two obstruction to eventual alternation was observed by
-- @DoyeonKim3604. Here it gives a quantitative bound on every prefix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97a0be64aefb6606384ea395e3e1f898b482fd9a/reductions/oeis-a360931.R2.lean (via LTS Wiki)
-- Credit: @samyycX (orbit and odd coverage arguments, adapted to the corrected statement)

namespace OMA.R_oeis_a360931_c2_R1

open OMA.S_oeis_a360931_c2 Finset Filter

-- Compare the parity counts separately among entries at most N and above N.
def H1 : Prop :=
  ∀ b : ℕ, ∃ k ≥ b, let N := 2^(8*k);
    let L := (range N).filter fun i => a (i+1) ≤ N
    L.card ≤ 2 * (L.filter fun i => Even (a (i+1))).card + k

def H2 : Prop :=
  ∃ b : ℕ, ∀ k ≥ b, let N := 2^(8*k);
    let U := (range N).filter fun i => ¬ a (i+1) ≤ N
    U.card ≤ 2 * (U.filter fun i => Even (a (i+1))).card + k

-- With no two selected indices adjacent, count the three-term progressions
-- of step two by intersecting the set with its translate twice.
theorem centers (A : Finset ℕ) (N : ℕ) (hs : A ⊆ range N)
    (hsep : ∀ i ∈ A, i+1 ∉ A) :
    2*A.card ≤ N+1 ∧ ∃ C : Finset ℕ, 5*A.card ≤ 2*N+4+C.card ∧
      ∀ i ∈ C, i ∈ A ∧ i+2 ∈ A ∧ i+4 ∈ A := by
  let F := A.image (fun i => i+1)
  let G := A.image (fun i => i+2)
  have hF : F.card = A.card := card_image_of_injective _ (by intro i j h; dsimp only at h; omega)
  have hG : G.card = A.card := card_image_of_injective _ (by intro i j h; dsimp only at h; omega)
  have hAF : Disjoint A F := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hsep j hj hi
  have hGF : Disjoint G F := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl,he⟩ := mem_image.mp hi
    exact hsep l hl (by rwa [show l+1 = j by omega])
  have hU : A ∪ F ⊆ range (N+1) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_range.mpr (by have := mem_range.mp (hs h); omega)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (by have := mem_range.mp (hs hj); omega)
  have hu := card_le_card hU
  rw [card_union_of_disjoint hAF, hF, card_range] at hu
  refine ⟨by omega,?_⟩
  have hV : (A ∪ G) ∪ F ⊆ range (N+2) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_range.mpr (by have := mem_range.mp (hs h); omega)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (by have := mem_range.mp (hs hj); omega)
    · exact mem_range.mpr (by have := mem_range.mp (hU (mem_union_right _ h)); omega)
  have hv := card_le_card hV
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAF,hGF⟩), hF, card_range] at hv
  let T := A.filter fun i => i+2 ∈ A
  have ht : T.image (fun i => i+2) = A ∩ G := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨h2,mem_image.mpr ⟨j,h1,rfl⟩⟩
    · intro h
      obtain ⟨ha,hg⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩
  have hT := card_union_add_card_inter A G
  rw [← ht, card_image_of_injective _ (by intro i j h; dsimp only at h; omega),hG] at hT
  let V := A.filter fun i => i+2 ∈ T
  have hV' : V.image (fun i => i+2) = T ∩ G := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨h2,mem_image.mpr ⟨j,h1,rfl⟩⟩
    · intro h
      obtain ⟨ha,hg⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩
  have hv' := card_union_add_card_inter T G
  rw [← hV', card_image_of_injective _ (by intro i j h; dsimp only at h; omega), hG] at hv'
  have hsub : T ∪ G ⊆ A ∪ G := union_subset_union (filter_subset _ _) (Subset.refl _)
  have hle := card_le_card hsub
  refine ⟨V,by omega,?_⟩
  intro i hi
  obtain ⟨hi',ht'⟩ := mem_filter.mp hi
  exact ⟨hi',(mem_filter.mp ht').1,(mem_filter.mp ht').2⟩

-- There is still an unused odd integer at most twice the available
-- non-selected positions plus three.
theorem unusedOdd (f : ℕ → ℕ) (A : Finset ℕ) (N : ℕ) (hs : A ⊆ range N)
    (hev : ∀ i ∈ A, Even (f i)) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 2*(N-A.card)+3 ∧ Odd m ∧ ∀ j < N, f j ≠ m := by
  let W := (range (N-A.card+1)).image (fun j => 2*j+3)
  have hw : W.card = N-A.card+1 := by
    unfold W
    rw [card_image_of_injective _ (by intro i j h; dsimp only at h; omega),card_range]
  have hu : ¬ W ⊆ ((range N) \ A).image f := by
    intro sub
    have h := (card_le_card sub).trans card_image_le
    rw [hw,card_sdiff_of_subset hs,card_range] at h
    omega
  obtain ⟨m,hm,hno⟩ := not_subset.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have hj' := mem_range.mp hj
  refine ⟨2*j+3,by omega,by omega,⟨j+1,by omega⟩,?_⟩
  intro i hi he
  apply hno
  refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_range.mpr hi,?_⟩,he⟩
  intro h
  have := Nat.even_iff.mp (hev i h)
  omega

-- The centers map injectively to small even terms, none a power of two.
theorem scarcity (f : ℕ → ℕ) (hinj : Function.Injective f)
    (hpos : ∀ i, 2 ≤ f i)
    (hv : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    (hg : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      Even (f i) → Odd (f (i+1)) → Odd z → f (i+2) ≤ z)
    (B : ℕ) (hn : ∀ i ≥ B, Even (f i) → ¬ Even (f (i+1)))
    (L N : ℕ) (he : 2^L = N) :
    6 * ((range N).filter fun i => Even (f i)).card + L ≤ 3*N + 6*B + 5 := by
  let E := (range N).filter fun i => Even (f i)
  let A := E.filter fun i => B ≤ i
  have hs : A ⊆ range N := (filter_subset _ _).trans (filter_subset _ _)
  have ev {i} (hi : i ∈ A) : Even (f i) := (mem_filter.mp (mem_filter.mp hi).1).2
  have od {i} (hi : i ∈ A) : Odd (f (i+1)) :=
    Nat.not_even_iff_odd.mp (hn i (mem_filter.mp hi).2 (ev hi))
  obtain ⟨hhalf,C,hsize,hC⟩ := centers A N hs
    (fun i hi h => (Nat.not_even_iff_odd.mpr (od hi)) (ev h))
  obtain ⟨m,hm,hm',hodd,hfree⟩ := unusedOdd f A N hs (fun _ h => ev h)
  let I := Icc 1 (N-A.card+1)
  let P := (range L).image (fun j => 2^j)
  let V := C.image (fun i => f (i+2) / 2)
  have hP : P.card = L := by
    unfold P
    rw [card_image_of_injective _ (Nat.pow_right_injective (by decide : 2 ≤ 2)),card_range]
  have hsubP : P ⊆ I := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hj' := mem_range.mp hj
    have hpow : 2^(j+1) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j+1 ≤ L by omega)).trans he.le
    rw [pow_succ] at hpow
    exact mem_Icc.mpr ⟨by exact Nat.one_le_pow _ _ (by decide),by omega⟩
  have hV : V.card = C.card := by
    apply card_image_of_injOn
    intro i hi j hj h
    have ei := Nat.even_iff.mp (ev (hC i hi).2.1)
    have ej := Nat.even_iff.mp (ev (hC j hj).2.1)
    change f (i+2) / 2 = f (j+2) / 2 at h
    have h' := hinj (show f (i+2) = f (j+2) by omega)
    omega
  have hsubV : V ⊆ I := by
    intro v h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,_⟩ := hC i hi
    have hi' := mem_range.mp (hs hb)
    have hsmall := hg i m (by omega) (fun j hj => hfree j (by omega)) (ev ha) (od ha) hodd
    have := hpos (i+2)
    apply mem_Icc.mpr
    omega
  have hd : Disjoint V P := by
    refine disjoint_left.mpr ?_
    intro v h₁ h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := mem_image.mp h₂
    obtain ⟨_,hmid,hend⟩ := hC i hi
    have heven := Nat.even_iff.mp (ev hmid)
    have hpow : f (i+2) = 2^(j+1) := by
      rw [pow_succ]
      omega
    obtain ⟨p,hp,hpdiv,hmod⟩ := hv (i+2)
    rw [hpow] at hpdiv
    have htwo := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdiv)).resolve_left hp.ne_one
    subst p
    apply Nat.not_even_iff_odd.mpr (od hmid)
    rw [Nat.even_iff]
    exact Eq.trans (show f (i+2+1) % 2 = f (i+2+2) % 2 from hmod) (Nat.even_iff.mp (ev hend))
  have htot := card_le_card (union_subset hsubV hsubP)
  rw [card_union_of_disjoint hd,hP,hV] at htot
  have hI : I.card = N-A.card+1 := by simp [I]
  have hE : E.card ≤ A.card+B := by
    have hsub : E ⊆ A ∪ range B := by
      intro i hi
      by_cases h : B ≤ i
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  change 6 * E.card + L ≤ 3*N + 6*B + 5
  omega

theorem balance (h1 : H1) (h2 : H2) (B : ℕ) :
    ∃ k ≥ B, let N := 2^(8*k);
      N ≤ 2*((range N).filter fun i => Even (a (i+1))).card + 2*k := by
  obtain ⟨b,hb⟩ := h2
  obtain ⟨k,hk,hk'⟩ := h1 (max B b)
  have hu := hb k (by omega)
  refine ⟨k,by omega,?_⟩
  let N : ℕ := 2^(8*k)
  let s := range N
  let p := fun i => a (i+1) ≤ N
  let q := fun i => Even (a (i+1))
  have ht := card_filter_add_card_filter_not (s:=s) p
  have ht' := card_filter_add_card_filter_not (s:=s.filter q) p
  simp only [filter_filter] at ht'
  have he : s.card = N := card_range _
  change (s.filter p).card ≤ 2 * ((s.filter p).filter q).card + k at hk'
  change (s.filter (fun i => ¬ p i)).card ≤ 2 * ((s.filter (fun i => ¬ p i)).filter q).card + k at hu
  simp only [filter_filter, and_comm] at hk' hu
  change N ≤ 2 * (s.filter q).card + 2*k
  omega


set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360931_c2.main := by
  intro lo hi
  let eligible (f : ℕ → ℕ) (n m : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ p ∣ f n ∧ f (n + 1) ≡ m [MOD p]

  let Greedy (f : ℕ → ℕ) : Prop :=
    ∀ n m, 2 ≤ m → (∀ i ≤ n + 1, f i ≠ m) → eligible f n m → f (n + 2) ≤ m

  have threshold {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) :
      ∃ N, ∀ n ≥ N, m < f n := by
    exact eventually_atTop.mp ((tendsto_atTop.1 hf.nat_tendsto_atTop) (m + 1))

  have prefix_bound (f : ℕ → ℕ) (N : ℕ) : ∃ C, ∀ i < N, f i ≤ C := by
    exact ⟨(Finset.range N).sup f, fun i hi => Finset.le_sup (f := f) (Finset.mem_range.mpr hi)⟩

  have missing_ineligible {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, f i ≠ m) :
      ∃ N, ∀ n ≥ N, ¬ eligible f n m := by
    obtain ⟨N, hN⟩ := threshold hinj m
    exact ⟨N, fun n hn hel =>
      (not_le_of_gt (hN (n + 2) (by omega))) (hg n m hm (fun i _ => hmiss i) hel)⟩

  have not_eventually_odd {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) : ¬ ∃ N, ∀ n ≥ N, Odd (f n) := by
    rintro ⟨N, hN⟩
    obtain ⟨C, hC⟩ := prefix_bound f N
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max N K
    have down (n : ℕ) (hn : B ≤ n) : f (n + 2) ≤ f (n + 1) := by
      by_contra! hup
      obtain ⟨p, hp, hpf, hmod⟩ := hv n
      have hpo := (hN n (by omega)).of_dvd_nat hpf
      have hyo := hN (n + 2) (by omega)
      have hdiv := hmod.dvd'
      have hpbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hup) hdiv
      let z := f (n + 2) - p
      have hz : f (n + 1) ≤ z := by unfold z; omega
      have hzb : C + 2 < z := (hK (n + 1) (by omega)).trans_le hz
      have hze : Even z := by
        unfold z
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb⟩ := hyo
        refine ⟨b - a, ?_⟩
        omega
      have hzunused (i : ℕ) (_ : i ≤ n + 1) : f i ≠ z := by
        intro heq
        by_cases hi : i < N
        · have := hC i hi
          omega
        · obtain ⟨a, ha⟩ := hN i (by omega)
          obtain ⟨b, hb⟩ := hze
          omega
      have hzp : z + p = f (n + 2) := by unfold z; omega
      have heq : z ≡ f (n + 2) [MOD p] := by
        rw [← hzp]
        exact (Nat.add_mod_right z p).symm
      have high := hg n z (by omega) hzunused ⟨p, hp, hpf, hmod.trans heq.symm⟩
      have := hp.pos
      omega
    have bounded (j : ℕ) : f (B + 1 + j) ≤ f (B + 1) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h := down (B + j) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.trans (by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih)
    obtain ⟨J, hJ⟩ := threshold hinj (f (B + 1))
    exact (not_le_of_gt (hJ (B + 1 + J) (by omega))) (bounded J)

  have even_tail_progression {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {N : ℕ} (hN : ∀ n ≥ N, Even (f n)) :
      ∃ B, N + 2 ≤ B ∧ ∀ n ≥ B, f (n + 1) = f n + 2 := by
    have helper (n m : ℕ) (hn : N ≤ n) (hm : 2 ≤ m) (he : Even m)
        (hu : ∀ i ≤ n + 1, f i ≠ m) : f (n + 2) ≤ m := by
      apply hg n m hm hu
      refine ⟨2, Nat.prime_two, even_iff_two_dvd.mp (hN n hn), ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (hN (n + 1) (by omega)))).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm
    have increasing {n k : ℕ} (hn : N + 2 ≤ n) (hk : n < k) (h2 : 2 ≤ f k) : f n < f k := by
      have hs : n - 2 + 2 = n := by omega
      have h := helper (n - 2) (f k) (by omega) h2 (hN k (by omega))
        (fun i hi he => by have := hinj he; omega)
      rw [hs] at h
      exact lt_of_le_of_ne h (fun he => (ne_of_lt hk) (hinj he))
    obtain ⟨C, hC⟩ := prefix_bound f (N + 2)
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max (N + 2) K
    refine ⟨B, le_max_left _ _, fun n hn => ?_⟩
    have hb : C + 2 < f n := hK n (by omega)
    have hstep : f n < f (n + 1) := increasing (by omega) (by omega) (by
      have := hK (n + 1) (by omega); omega)
    have hx (i : ℕ) (hi : i ≤ n) : f i ≠ f n + 2 := by
      intro heq
      by_cases hi' : i < N + 2
      · have := hC i hi'
        omega
      · by_cases hin : i = n
        · subst i; omega
        · have := increasing (n := i) (k := n) (by omega) (by omega) (by omega)
          omega
    have hsmall := helper (n - 1) (f n + 2) (by omega) (by omega)
      ((hN n (by omega)).add (by decide)) (fun i hi => hx i (by omega))
    rw [show n - 1 + 2 = n + 1 by omega] at hsmall
    obtain ⟨a, ha⟩ := hN n (by omega)
    obtain ⟨b, hb'⟩ := hN (n + 1) (by omega)
    omega

  -- Every odd integer at least three occurs in the greedy orbit from `2, 3`.
  have covers_odds {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) (h3 : f 1 = 3)
      {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) : ∃ n, f n = m := by
    by_contra! hmiss
    have hm5 : 5 ≤ m := by
      obtain ⟨k, hk⟩ := hmo
      have hne := hmiss 1
      omega
    obtain ⟨N, hN⟩ := missing_ineligible hinj hg (by omega : 2 ≤ m) hmiss
    have propagate (n : ℕ) (hn : N ≤ n) (he : Even (f n)) : Even (f (n + 1)) := by
      rcases (f (n + 1)).even_or_odd with hi | ho
      · exact hi
      · exfalso
        refine hN n hn ⟨2, Nat.prime_two, even_iff_two_dvd.mp he, ?_⟩
        obtain ⟨k, hk⟩ := ho
        obtain ⟨j, hj⟩ := hmo
        change f (n + 1) % 2 = m % 2
        omega
    obtain ⟨M, hMN, hM⟩ : ∃ M ≥ N, Even (f M) := by
      by_contra! h
      apply not_eventually_odd hinj hg hv
      exact ⟨N, fun n hn => ((f n).even_or_odd).resolve_left (h n hn)⟩
    have allEven (n : ℕ) (hn : M ≤ n) : Even (f n) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction j with
      | zero => simpa using hM
      | succ j ih => exact propagate (M + j) (by omega) (ih (by omega))
    obtain ⟨B, hBM, hB⟩ := even_tail_progression hinj hg allEven
    have progression (j : ℕ) : f (B + j) = f B + 2 * j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [show B + (i + 1) = B + i + 1 by omega, hB (B + i) (by omega), ih]
        omega
    let p := (m - 2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m - 2 := Nat.minFac_dvd _
    obtain ⟨c, hc⟩ := allEven B (by omega)
    let j := p * (c + 1) - c
    have hj : c ≤ p * (c + 1) := by
      calc c ≤ c + 1 := Nat.le_succ c
        _ = 1 * (c + 1) := (one_mul _).symm
        _ ≤ p * (c + 1) := Nat.mul_le_mul_right _ hp.one_lt.le
    have hdiv : p ∣ f (B + j) := by
      rw [progression j, hc]
      refine ⟨2 * (c + 1), ?_⟩
      have heq : c + j = p * (c + 1) := by unfold j; omega
      calc c + c + 2 * j = 2 * (c + j) := by omega
        _ = p * (2 * (c + 1)) := by rw [heq]; ring
    refine hN (B + j) (by omega) ⟨p, hp, hdiv, ?_⟩
    have heq := Nat.modEq_zero_iff_dvd.mpr hdiv |>.trans (Nat.modEq_zero_iff_dvd.mpr hpm).symm
    have hplus := heq.add_right 2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hplus
    simpa only [hB (B + j) (by omega)] using hplus


  have gcd_iff (u v m : ℕ) (hu : 0 < u) :
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - v)) u ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ v ≡ m [MOD p] := by
    constructor
    · intro h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
      refine ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), Nat.modEq_iff_dvd.mpr ?_⟩
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
    · rintro ⟨p, hp, hpu, hv⟩
      have hpd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hv))
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu) (Nat.dvd_gcd hpd hpu))

  let Candidates (l : List ℕ) : Set ℕ :=
    {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

  have candidates_nonempty {l : List ℕ} (hl : 1 < l.getD 1 0) :
      (Candidates l).Nonempty := by
    let m := l.getD 0 0 + (l.sum + 2) * l.getD 1 0
    have hmul : l.sum + 2 ≤ (l.sum + 2) * l.getD 1 0 := by
      simpa only [mul_one] using Nat.mul_le_mul_left (l.sum + 2) (by omega : 1 ≤ l.getD 1 0)
    have hm : l.sum + 2 ≤ m := by unfold m; omega
    have hI : (l.getD 1 0 : ℤ) ∣ (m : ℤ) - (l.getD 0 0 : ℤ) := by
      refine ⟨(l.sum : ℤ) + 2, ?_⟩
      unfold m
      push_cast
      ring
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hI)
    exact ⟨m, by omega, fun h => by have := List.le_sum_of_mem h; omega,
      hl.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hd dvd_rfl))⟩

  have next_mem {l : List ℕ} (hl : 1 < l.getD 1 0) : next l ∈ Candidates l :=
    Nat.sInf_mem (candidates_nonempty hl)

  let orbit (n : ℕ) : ℕ := (terms n).getD 1 0

  have orbit_next (n : ℕ) : orbit (n + 2) = next (terms n) := rfl

  have orbit_last (n : ℕ) : orbit (n + 1) = (terms n).getD 0 0 := rfl

  have orbit_gt_pair (n : ℕ) : 1 < orbit n ∧ 1 < orbit (n + 1) := by
    induction n with
    | zero => exact (by decide : 1 < 2 ∧ 1 < 3)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [orbit_next n]
      exact (next_mem ih.1).1

  have mem_terms (m n : ℕ) : m ∈ terms n ↔ ∃ i ≤ n + 1, orbit i = m := by
    induction n with
    | zero =>
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    | succ n ih =>
      rw [terms, List.mem_cons, ← orbit_next, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n + 2, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases he : i = n + 2
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨i, by omega, rfl⟩

  have orbit_inj : Function.Injective orbit := by
    have hneq {i j : ℕ} (hij : i < j) : orbit i ≠ orbit j := by
      intro heq
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hi : i = 0 := by omega
          subst i
          cases (show (2 : ℕ) = 3 from heq)
        | succ j =>
          have hn := (next_mem (orbit_gt_pair j).1).2.1
          exact hn ((mem_terms _ _).mpr ⟨i, by omega, heq.trans (orbit_next j)⟩)
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hneq h heq).elim
    · exact h
    · exact (hneq h heq.symm).elim

  have orbit_greedy : Greedy orbit := by
    intro n m hm hu he
    rw [orbit_next]
    change sInf (Candidates (terms n)) ≤ m
    apply Nat.sInf_le
    change 1 < m ∧ m ∉ terms n ∧ _
    refine ⟨by omega, fun hm => ?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := (mem_terms m n).mp hm
      exact hu i hi h
    · rw [← orbit_last]
      exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mpr he

  have orbit_valid (n : ℕ) : eligible orbit n (orbit (n + 2)) := by
    rw [orbit_next]
    exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mp
      (next_mem (orbit_gt_pair n).1).2.2

  have a_succ (n : ℕ) : a (n + 1) = orbit n := by
    have hlen (i : ℕ) : (terms i).length = i + 2 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [terms, List.length_cons, ih]
    unfold a
    rw [Nat.add_sub_cancel, List.getD_reverse n (by rw [hlen]; omega), hlen]
    rw [show n + 1 + 2 - 1 - n = 2 by omega]
    rfl

  have covers_odds_exact {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) :
      ∃ n ≥ 1, a n = m := by
    obtain ⟨n, hn⟩ := covers_odds orbit_inj orbit_greedy orbit_valid rfl hm hmo
    exact ⟨n + 1, by omega, (a_succ n).trans hn⟩


  have adjacent : ∀ B : ℕ, ∃ k ≥ B, Even (a k) ∧ Even (a (k+1)) := by
    intro B
    by_contra! no
    obtain ⟨k,hk,hcount⟩ := balance lo hi (3*B+4)
    have hsep (i : ℕ) (hi : B ≤ i) (he : Even (orbit i)) : ¬ Even (orbit (i+1)) := by
      have hs := no (i+1) (by omega)
      rw [a_succ i, a_succ (i+1)] at hs
      exact hs he
    have hg (i z : ℕ) (hz : 2 ≤ z) (hf : ∀ j ≤ i+1, orbit j ≠ z)
        (he : Even (orbit i)) (ho : Odd (orbit (i+1))) (hoz : Odd z) : orbit (i+2) ≤ z := by
      apply orbit_greedy i z hz hf
      refine ⟨2, Nat.prime_two, even_iff_two_dvd.mp he, ?_⟩
      obtain ⟨r,hr⟩ := ho
      obtain ⟨s,hz'⟩ := hoz
      change orbit (i+1) % 2 = z % 2
      omega
    have bound := scarcity orbit orbit_inj (fun i => (orbit_gt_pair i).1)
      orbit_valid hg B hsep (8*k) (2^(8*k)) rfl
    dsimp only at hcount
    simp only [a_succ] at hcount
    omega
  have a_at {n : ℕ} (hn : 1 ≤ n) : a n = orbit (n - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm 1 j] using a_succ j
  have even_coverage {m : ℕ} (hm : 2 ≤ m) (hmE : Even m) : ∃ n ≥ 1, a n = m := by
    by_contra! miss
    have miss_orbit (n : ℕ) : orbit n ≠ m := by
      exact fun h => miss (n + 1) (by omega) ((a_succ n).trans h)
    obtain ⟨N, hN⟩ := missing_ineligible orbit_inj orbit_greedy hm miss_orbit
    obtain ⟨k, hk, hkE, hk'E⟩ := adjacent (N + 1)
    have hk₁ : 1 ≤ k := by omega
    have hk₂ : 1 ≤ k + 1 := by omega
    rw [a_at hk₁] at hkE
    rw [a_at hk₂, Nat.add_sub_cancel] at hk'E
    apply hN (k - 1) (by omega)
    change ∃ p : ℕ, p.Prime ∧ p ∣ orbit (k - 1) ∧ orbit (k - 1 + 1) ≡ m [MOD p]
    rw [show k - 1 + 1 = k by omega]
    exact ⟨2, Nat.prime_two, even_iff_two_dvd.mp hkE,
      (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hk'E)).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hmE)).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    rw [a_at hn]
    exact (orbit_gt_pair (n - 1)).1
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [a_at hi, a_at hj] at he
    have := orbit_inj he
    omega
  · intro m hm
    change 2 ≤ m at hm
    rcases m.even_or_odd with he | ho
    · exact even_coverage hm he
    · have hm₃ : 3 ≤ m := by obtain ⟨k, hk⟩ := ho; omega
      exact covers_odds_exact hm₃ ho

end OMA.R_oeis_a360931_c2_R1
