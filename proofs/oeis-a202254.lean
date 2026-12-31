import OMAStatements.S_oeis_a202254

-- Problem: A202254: Number of zero-sum -n..n arrays of 4 elements with adjacent differences in -n..n.
-- Credit: @ceejcake
-- Proof: Parameterize by (s, b, a) with s = f 1 + f 2, b = f 1, a = f 0.
-- Valid (s, b) are exactly |s| <= n and |s - 2b| <= n, and for each (s, b), a ranges over an interval
-- of length 2n + 1 - (max S - min S), whose slice sum over b has a closed form linear in n.

namespace ProofA202254

open OMA.S_oeis_a202254
open Finset
open scoped Classical
noncomputable section

private def box (n : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Icc (-(n : ℤ)) n)

private lemma mem_box_of_isValid {n : ℕ} {f : Fin 4 → ℤ} (hf : isValid n f) : f ∈ box n := by
  simp only [box, Fintype.mem_piFinset, mem_Icc]
  exact hf.1

noncomputable instance fintypeValid (n : ℕ) : Fintype {f : Fin 4 → ℤ // isValid n f} :=
  Fintype.ofFinset ((box n).filter (isValid n)) (fun f => by
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_box_of_isValid h, h⟩⟩)

-- Interval bounds for a = f 0 given (n, s, b) where s = f 1 + f 2 and b = f 1:
-- a ∈ [-n, n] ∩ [-s-n, -s+n] ∩ [b-n, b+n] ∩ [b-2s-n, b-2s+n]
private def loA (n : ℕ) (s b : ℤ) : ℤ :=
  -(n : ℤ) + max (max 0 (-s)) (max b (b - 2 * s))

private def hiA (n : ℕ) (s b : ℤ) : ℤ :=
  (n : ℤ) + min (min 0 (-s)) (min b (b - 2 * s))


private def sbaSet (n : ℕ) : Finset (Σ _ : ℤ, Σ _ : ℤ, ℤ) :=
  (Icc (-(n : ℤ)) n).sigma fun s =>
    ((Icc (-(n : ℤ)) n).filter fun b => -(n : ℤ) ≤ s-2*b ∧ s-2*b ≤ n).sigma fun b =>
      Icc (loA n s b) (hiA n s b)

private lemma mem_sbaSet {n : ℕ} {s b a : ℤ} :
    ⟨s, b, a⟩ ∈ sbaSet n ↔
      -(n : ℤ) ≤ s ∧ s ≤ n ∧ -(n : ℤ) ≤ s-2*b ∧ s-2*b ≤ n ∧
      loA n s b ≤ a ∧ a ≤ hiA n s b := by
  simp only [sbaSet,mem_sigma,mem_Icc,mem_filter]
  omega

-- Bijection: valid arrays ↔ sbaSet n
private lemma card_valid_eq_sba (n : ℕ) :
    ((box n).filter (isValid n)).card = (sbaSet n).card := by
  refine card_bij (fun f _ => ⟨f 1 + f 2, f 1, f 0⟩) ?_ ?_ ?_
  · intro f hf
    rw [mem_filter] at hf
    rcases hf.2 with ⟨hb, hsum, hd0, hd1, hd2⟩
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    rw [mem_sbaSet]
    unfold loA hiA
    omega
  · intro f1 hf1 f2 hf2 h
    rw [mem_filter] at hf1 hf2
    have hs1 := hf1.2.2.1; have hs2 := hf2.2.2.1
    have he := congrArg (fun u => (u.1,u.2.1,u.2.2)) h
    simp only [Prod.mk.injEq] at he
    ext i
    match i with | 0 => omega | 1 => omega | 2 => omega | 3 => omega
  · intro ⟨s, b, a⟩ hsba
    rw [mem_sbaSet] at hsba
    rcases hsba with ⟨hs1, hs2, hb1, hb2, ha1, ha2⟩
    unfold loA at ha1; unfold hiA at ha2
    let f : Fin 4 → ℤ := ![a,b,s-b,-s-a]
    have hval : isValid n f := by
      simp [f,isValid,Fin.forall_fin_succ]
      omega
    refine ⟨f, mem_filter.mpr ⟨mem_box_of_isValid hval,hval⟩, ?_⟩
    simp [f]

-- Slice cardinality for a given s ∈ [-n, n]
private def sliceCard (n : ℕ) (s : ℤ) : ℕ :=
  ∑ b ∈ (Icc (-(n : ℤ)) n).filter (fun b => -(n : ℤ) ≤ s - 2 * b ∧ s - 2 * b ≤ n),
    (Icc (loA n s b) (hiA n s b)).card

private lemma card_sbaSet_eq_sum (n : ℕ) :
    (sbaSet n).card = ∑ s ∈ Icc (-(n : ℤ)) n, sliceCard n s := by
  simp [sbaSet, sliceCard, card_sigma]

-- Symmetry: sliceCard n (-s) = sliceCard n s (via b ↦ -b)
private lemma sliceCard_neg (n : ℕ) (s : ℤ) : sliceCard n (-s) = sliceCard n s := by
  unfold sliceCard
  apply sum_nbij' (fun b => -b) (fun b => -b) <;>
    simp [loA,hiA,Int.card_Icc] <;> intros <;> omega

-- Exact closed form for sliceCard n s when s = (s' : ℕ) ≤ n, written in terms of k = n - s'
private def sliceVal (n k : ℕ) : ℕ :=
  (n + 1 - k % 2) * (2 * k + 1) - (k / 2) * (k / 2 + 1)

private lemma sliceCard_nat (n s : ℕ) (hs : s ≤ n) :
    sliceCard n (s : ℤ) = sliceVal n (n - s) := by
  unfold sliceCard sliceVal
  let p : ℕ := (n - s) / 2
  have hB : (Icc (-(n : ℤ)) n).filter (fun b => -(n : ℤ) ≤ (s : ℤ) - 2 * b ∧ (s : ℤ) - 2 * b ≤ n) =
      Icc (-(p : ℤ)) ((s + p : ℕ) : ℤ) := by
    ext b
    simp only [mem_filter, mem_Icc]
    push_cast; omega
  rw [hB]
  -- Split Icc (-p) (s + p) into Icc (-p) (-1), Icc 0 s, and Icc (s + 1) (s + p)
  have hsplit1 : Icc (-(p : ℤ)) ((s + p : ℕ) : ℤ) =
      Icc (-(p : ℤ)) (-1) ∪ (Icc (0 : ℤ) (s : ℤ) ∪ Icc ((s : ℤ) + 1) ((s + p : ℕ) : ℤ)) := by
    ext b; simp only [mem_Icc, mem_union]; push_cast; omega
  have hd1 : Disjoint (Icc (-(p : ℤ)) (-1))
      (Icc (0 : ℤ) (s : ℤ) ∪ Icc ((s : ℤ) + 1) ((s + p : ℕ) : ℤ)) := by
    rw [disjoint_left]; intro b h1 h2
    simp only [mem_Icc, mem_union] at h1 h2; omega
  have hd2 : Disjoint (Icc (0 : ℤ) (s : ℤ)) (Icc ((s : ℤ) + 1) ((s + p : ℕ) : ℤ)) := by
    rw [disjoint_left]; intro b h1 h2
    simp only [mem_Icc] at h1 h2; omega
  rw [hsplit1, sum_union hd1, sum_union hd2]
  -- Helper: triangular sum ∑_{j=1}^p j = p*(p+1)/2
  have htri : ∀ m : ℕ, 2 * (∑ j ∈ Icc 1 m, j) = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hI, sum_insert (by simp)]; nlinarith
  -- Part 1: b ∈ Icc (-p) (-1) -> card = 2*(n - s) + 1 + b (so sum over j = -b ∈ 1..p of (2*(n-s)+1-j))
  have hs1 : ∑ b ∈ Icc (-(p : ℤ)) (-1), (Icc (loA n (s : ℤ) b) (hiA n (s : ℤ) b)).card =
      ∑ j ∈ Icc 1 p, (2 * (n - s) + 1 - j) := by
    refine sum_bij (fun b _ => (-b).toNat) ?_ ?_ ?_ ?_
    · intro b hb; rw [mem_Icc] at hb ⊢; omega
    · intro b1 hb1 b2 hb2 h; rw [mem_Icc] at hb1 hb2; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨-(j : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b hb; rw [mem_Icc] at hb
      rw [Int.card_Icc]; unfold loA hiA
      omega
  -- Part 2: b ∈ Icc 0 s -> card = 2*(n - s) + 1
  have hs2 : ∑ b ∈ Icc (0 : ℤ) (s : ℤ), (Icc (loA n (s : ℤ) b) (hiA n (s : ℤ) b)).card =
      (s + 1) * (2 * (n - s) + 1) := by
    have hcongr : ∀ b ∈ Icc (0 : ℤ) (s : ℤ),
        (Icc (loA n (s : ℤ) b) (hiA n (s : ℤ) b)).card = 2 * (n - s) + 1 := by
      intro b hb; rw [mem_Icc] at hb
      rw [Int.card_Icc]; unfold loA hiA
      omega
    rw [sum_congr rfl hcongr, sum_const, Int.card_Icc, smul_eq_mul]
    have : ((s : ℤ) + 1 - 0).toNat = s + 1 := by omega
    rw [this]
  -- Part 3: b ∈ Icc (s + 1) (s + p) -> card = 2*(n - s) + 1 - (b - s)
  have hs3 : ∑ b ∈ Icc ((s : ℤ) + 1) ((s + p : ℕ) : ℤ),
      (Icc (loA n (s : ℤ) b) (hiA n (s : ℤ) b)).card =
      ∑ j ∈ Icc 1 p, (2 * (n - s) + 1 - j) := by
    refine sum_bij (fun b _ => (b - (s : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro b hb; rw [mem_Icc] at hb ⊢; push_cast at hb; omega
    · intro b1 hb1 b2 hb2 h; rw [mem_Icc] at hb1 hb2; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨(s : ℤ) + (j : ℤ), mem_Icc.mpr ⟨by omega, by push_cast; omega⟩, by omega⟩
    · intro b hb; rw [mem_Icc] at hb; push_cast at hb
      rw [Int.card_Icc]; unfold loA hiA
      omega
  rw [hs1, hs2, hs3]
  -- Evaluate 2 * ∑_{j=1}^p (2*(n-s) + 1 - j) + (s + 1) * (2*(n-s) + 1)
  have hsum_j : (∑ j ∈ Icc 1 p, (2 * (n - s) + 1 - j)) + (∑ j ∈ Icc 1 p, j) =
      p * (2 * (n - s) + 1) := by
    rw [← sum_add_distrib]
    have hcongr : ∀ j ∈ Icc 1 p, (2 * (n - s) + 1 - j) + j = 2 * (n - s) + 1 := by
      intro j hj; rw [mem_Icc] at hj; omega
    rw [sum_congr rfl hcongr, sum_const, Nat.card_Icc, smul_eq_mul]
    have : p + 1 - 1 = p := by omega
    rw [this]
  have hp_tri := htri p
  have hmod : n + 1 - (n - s) % 2 = 2 * p + s + 1 := by omega
  rw [hmod]
  have le : p*(p+1) ≤ (2*p+s+1)*(2*(n-s)+1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith [Nat.sub_add_cancel le]

-- Consecutive slices have quadratic sum. Keep n fixed when adding a pair.
private lemma evenV (n m : ℕ) (h : 2*m ≤ n) :
    sliceVal n (2*m) + m*(m+1) = (n+1)*(4*m+1) := by
  simp only [sliceVal, show 2*m % 2 = 0 by omega, show 2*m / 2 = m by omega,
    show 2*(2*m) = 4*m by omega, Nat.sub_zero]
  exact Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))

private lemma oddV (n m : ℕ) (h : 2*m+1 ≤ n) :
    sliceVal n (2*m+1) + m*(m+1) = n*(4*m+3) := by
  simp only [sliceVal, show (2*m+1)%2 = 1 by omega, show (2*m+1)/2 = m by omega,
    show 2*(2*m+1)+1 = 4*m+3 by omega, Nat.add_sub_cancel]
  exact Nat.sub_add_cancel (Nat.mul_le_mul (by omega) (by omega))

private lemma pairs (n m : ℕ) (h : 2*m ≤ n+1) :
    3 * (∑ k ∈ range (2*m), sliceVal n k) + 2*m^3 + m = 12*n*m^2 + 6*m^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ]
    nlinarith only [ih (by omega), evenV n m (by omega), oddV n m (by omega)]

private lemma doubleSum (f : ℤ → ℕ) (hf : ∀ s, f (-s) = f s) (m : ℕ) :
    (∑ i ∈ Icc (-(m:ℤ)) m, f i) + f 0 = 2 * ∑ i ∈ range (m+1), f i := by
  induction m with
  | zero => simp [two_mul]
  | succ m ih =>
    have e : Icc (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ) =
        insert (-((m+1:ℕ):ℤ)) (insert ((m+1:ℕ):ℤ) (Icc (-(m:ℤ)) m)) := by
      ext; simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega),hf,sum_range_succ]
    omega

private lemma a_eq_sliceVal (n : ℕ) :
    a n = 2 * (∑ k ∈ range (n + 1), sliceVal n k) - sliceVal n n := by
  have ha : a n = ((box n).filter (isValid n)).card := by
    unfold a
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset _ _
  rw [ha, card_valid_eq_sba, card_sbaSet_eq_sum]
  have ds := doubleSum (sliceCard n) (sliceCard_neg n) n
  have hx : (∑ i ∈ range (n+1), sliceCard n i) = ∑ k ∈ range (n+1), sliceVal n k := by
    rw [← sum_range_reflect (sliceVal n)]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    exact sliceCard_nat _ _ (by omega)
  rw [hx, show sliceCard n 0 = sliceVal n n by simpa using sliceCard_nat n 0 (by omega)] at ds
  omega

theorem main :
    (∀ n : ℕ, 1 ≤ n → Even n → 12 * a n = 22 * n ^ 3 + 33 * n ^ 2 + 26 * n + 12) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → 12 * a n = 22 * n ^ 3 + 33 * n ^ 2 + 26 * n + 3) := by
  constructor
  · rintro n _ ⟨m, rfl⟩
    rw [← two_mul,a_eq_sliceVal,sum_range_succ]
    rw [show ∀ u v : ℕ, 2*(u+v)-v=2*u+v by intros; omega]
    nlinarith only [pairs (2*m) m (by omega),evenV (2*m) m (by omega)]
  · rintro _ _ ⟨m,rfl⟩
    rw [a_eq_sliceVal]
    have hp := pairs (2*m+1) (m+1) (by omega)
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ] at hp
    rw [sum_range_succ,show ∀ u v : ℕ, 2*(u+v)-v=2*u+v by intros; omega]
    nlinarith only [hp,oddV (2*m+1) m (by omega)]

end
end ProofA202254

theorem OMA.solution : type_of% @OMA.S_oeis_a202254.main :=
  ProofA202254.main
