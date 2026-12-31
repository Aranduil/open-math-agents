import OMAStatements.S_oeis_a104157

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A104157 (Max Alekseyev's conjecture)
-- Source: https://doi.org/10.1112/S0024610799007863 (P. Shiu, Strings of Congruent Primes)
/-!
Index every entry by its position in the prime window. Double counting
gives both the total and the parity test. A window starting at the prime
2 is impossible since exactly one row contains its only even entry.
This proves the lower bound on the starting index for *all* orders > 4.

For order 5 we give the full square with common sum 313 and certify the
first admissible window. For larger orders H1 is a special case of Shiu's
theorem on strings of consecutive congruent primes. H2 is the construction
problem at a given first admissible window, with the first row and first
column equations removed by conservation of the total.
-/

namespace OMA.R_oeis_a104157_R2
open OMA.S_oeis_a104157 Finset

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    ∀ t < n ^ 2, Nat.nth Nat.Prime (k + t) % (2 * n) = 1

def H2 : Prop := ∀ n k : ℕ, 6 ≤ n → 1 ≤ k → n ∣ winSum n k →
    (winSum n k / n) % 2 = n % 2 →
    (∀ i : ℕ, 1 ≤ i → i < k → n ∣ winSum n i → (winSum n i / n) % 2 ≠ n % 2) →
    ∃ e : (Fin n × Fin n) ≃ Fin (n ^ 2),
      let f := fun i j => Nat.nth Nat.Prime (k + (e (i,j)).val)
      let s := winSum n k / n
      (∀ i : Fin n, i.val ≠ 0 → ∑ j, f i j = s) ∧ (∀ j : Fin n, j.val ≠ 0 → ∑ i, f i j = s) ∧
      (∑ i, f i i = s) ∧ (∑ i, f i (Fin.rev i) = s)

section

private lemma inf_primes : (Set.ofPred Nat.Prime).Infinite :=
  fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove

private lemma odd_entry (i : ℕ) (hi : 0 < i) : Nat.nth Nat.Prime i % 2 = 1 := by
  have above := Nat.nth_strictMono inf_primes hi
  rw [Nat.nth_prime_zero_eq_two] at above
  exact (Nat.nth_mem_of_infinite inf_primes i).eq_two_or_odd.resolve_left above.ne'

private lemma odd_line {n : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i % 2 = 1) :
    (∑ i, f i) % 2 = n % 2 := by
  rw [Finset.sum_nat_mod]
  simp [h]

private lemma total {n k : ℕ} {f : Fin n → Fin n → ℕ}
    (e : (Fin n × Fin n) ≃ Fin (n ^ 2))
    (hf : ∀ i j, f i j = Nat.nth Nat.Prime (k + (e (i,j)).val)) :
    ∑ i, ∑ j, f i j = winSum n k := by
  let g := fun t : ℕ => Nat.nth Nat.Prime (k+t)
  calc
    _ = ∑ z : Fin n × Fin n, f z.1 z.2 :=
      (Fintype.sum_prod_type (fun z : Fin n × Fin n => f z.1 z.2)).symm
    _ = ∑ t : Fin (n^2), g t.val :=
      Fintype.sum_equiv e _ _ fun z => hf z.1 z.2
    _ = _ := Fin.sum_univ_eq_sum_range g (n^2)

private lemma necessary {n k : ℕ} (hn : 4 < n) (h : IsMagic n k) :
    1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2 := by
  obtain ⟨f,inj,mem,s,rows,_,_,_⟩ := h
  have witness (p : Fin n × Fin n) :
      ∃ t : Fin (n ^ 2), f p.1 p.2 = Nat.nth Nat.Prime (k + t.val) := by
    obtain ⟨t,ht,eq⟩ := mem p.1 p.2
    exact ⟨⟨t,ht⟩,eq⟩
  choose e he using witness
  have ei : Function.Injective e := by
    intro x y heq
    apply inj
    exact (he x).trans (by rw [heq, ← he y])
  have eb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨ei, by simp [Fintype.card_prod, pow_two]⟩
  let E := Equiv.ofBijective e eb
  have all : winSum n k = n*s := by
    rw [← total (f := f) E (fun i j => he (i,j))]
    simp [rows]
  have line (i : Fin n) (hi : ∀ j, 0 < k + (e (i,j)).val) : s%2 = n%2 := by
    rw [← rows i]
    exact odd_line _ fun j => by rw [he (i,j)]; exact odd_entry _ (hi j)
  have hk : 1 ≤ k := by
    by_contra! hlt
    have hz : k = 0 := by omega
    obtain ⟨⟨u,v⟩,hu⟩ := eb.2 (⟨0,by positivity⟩ : Fin (n^2))
    have other (i j : Fin n) (hij : (i,j) ≠ (u,v)) :
        0 < k + (e (i,j)).val := by
      by_contra! hle
      apply hij
      apply ei
      rw [hu]
      apply Fin.ext
      change (e (i,j)).val = 0
      omega
    let w : Fin n := if u.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have wu : w ≠ u := by
      intro h
      have hw := congrArg Fin.val h
      unfold w at hw
      split at hw <;> simp only at hw <;> omega
    have good := line w fun j => other w j fun h => wu (congrArg Prod.fst h)
    have bad : s%2 = (n-1)%2 := by
      rw [← rows u, Finset.sum_nat_mod, ← Finset.sum_erase_add _ _ (mem_univ v)]
      have hzv : f u v = 2 := by
        rw [he (u,v),hu,hz]
        exact Nat.nth_prime_zero_eq_two
      have rest : (∑ j ∈ univ.erase v, f u j % 2) = n - 1 := by
        have h1 (j : Fin n) (hj : j ∈ univ.erase v) : f u j % 2 = 1 := by
          rw [he (u,j)]
          exact odd_entry _ (other u j fun h => (mem_erase.mp hj).1 (congrArg Prod.snd h))
        rw [Finset.sum_congr rfl h1]
        simp [card_erase_of_mem]
      rw [rest,hzv]
      simp
    omega
  rw [all,Nat.mul_div_cancel_left _ (by omega : 0 < n)]
  exact ⟨hk,dvd_mul_right _ _,line ⟨0,by omega⟩ (fun j => by omega)⟩

private def primes30 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private lemma nth30 (i : ℕ) (hi : i < 30) :
    Nat.nth Nat.Prime i = primes30.getD i 0 := by
  have facts : ∀ j : Fin 30, (primes30.getD j.val 0).Prime ∧
      Nat.count Nat.Prime (primes30.getD j.val 0) = j.val := by decide +kernel
  obtain ⟨hp,hq⟩ := facts ⟨i,hi⟩
  exact (congrArg (Nat.nth Nat.Prime) hq.symm).trans (Nat.nth_count hp)

private def grid : Fin 5 → Fin 5 → ℕ :=
  ![![103,29,79,31,71],![43,37,101,73,59],![17,109,61,13,113],
    ![83,41,53,89,47],![67,97,19,107,23]]

private lemma five : IsMagic 5 5 ∧
    ∀ i : ℕ, 1 ≤ i → i < 5 → 5 ∣ winSum 5 i → (winSum 5 i / 5) % 2 ≠ 5 % 2 := by
  constructor
  · have inj : ∀ x y : Fin 5 × Fin 5, grid x.1 x.2 = grid y.1 y.2 → x = y := by decide +kernel
    have mem : ∀ i j, ∃ t : Fin 25, grid i j = primes30.getD (5 + t.val) 0 := by decide +kernel
    refine ⟨grid,fun {x y} => inj x y,?_,313,?_⟩
    · intro i j
      obtain ⟨t,ht⟩ := mem i j
      exact ⟨t.val,t.isLt,ht.trans (nth30 _ (by omega)).symm⟩
    · decide +kernel
  · intro i hi hlt
    have test : ∀ j : Fin 5, 1 ≤ j.val →
        let w := ∑ t ∈ range 25, primes30.getD (j.val+t) 0
        5 ∣ w → w / 5 % 2 ≠ 5 % 2 := by decide +kernel
    have he : winSum 5 i = ∑ t ∈ range 25, primes30.getD (i+t) 0 :=
      Finset.sum_congr rfl fun t ht => nth30 _ (by
        have h : t < 25 := mem_range.mp ht
        omega)
    rw [he]
    exact test ⟨i,hlt⟩ hi

private lemma window {n : ℕ} (hn : 6 ≤ n) (str : H1) :
    ∃ k : ℕ, 1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2 := by
  obtain ⟨k,hk,h⟩ := str n hn
  let q := fun t => Nat.nth Nat.Prime (k+t) / (2*n)
  have he : winSum n k = n*(n + 2 * ∑ t ∈ range (n^2), q t) := by
    calc
      _ = ∑ t ∈ range (n^2), (1 + (2*n)*q t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← h t (mem_range.mp ht)]
        exact (Nat.mod_add_div _ _).symm
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, card_range, smul_eq_mul]
        ring
  refine ⟨k,hk,?_,?_⟩
  · exact ⟨_,he⟩
  · rw [he,Nat.mul_div_cancel_left _ (by omega : 0 < n)]
    omega

private lemma first_sum {n : ℕ} (f : Fin n → ℕ) (s : ℕ)
    (h : ∑ i, f i = n*s) (away : ∀ i, i.val ≠ 0 → f i = s) : ∀ i, f i = s := by
  intro i
  by_cases hi : i.val ≠ 0
  · exact away i hi
  have eq : ∑ j, f j = ∑ _j : Fin n, s := by simp [h]
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ (fun _ => s) (mem_univ i)] at eq
  have rest : (∑ j ∈ univ.erase i, f j) = ∑ _j ∈ univ.erase i, s :=
    Finset.sum_congr rfl fun j hj => away j fun hz =>
      (mem_erase.mp hj).1 (Fin.ext (hz.trans (not_not.mp hi).symm))
  rw [rest] at eq
  exact Nat.add_left_cancel eq

private lemma construct {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k)
    (hd : n ∣ winSum n k) (hp : (winSum n k / n) % 2 = n % 2)
    (least : ∀ i : ℕ, 1 ≤ i → i < k → n ∣ winSum n i → (winSum n i / n) % 2 ≠ n % 2)
    (build : H2) : IsMagic n k := by
  obtain ⟨e,rows,cols,d₁,d₂⟩ := build n k hn hk hd hp least
  let f := fun i j => Nat.nth Nat.Prime (k + (e (i,j)).val)
  let s := winSum n k / n
  have sum : ∑ i, ∑ j, f i j = n*s :=
    (total (k := k) (f := f) e (fun _ _ => rfl)).trans (Nat.mul_div_cancel' hd).symm
  refine ⟨f,?_,fun i j => ⟨_,(e (i,j)).isLt,rfl⟩,s,first_sum _ _ sum rows,?_,d₁,d₂⟩
  · intro x y he
    apply e.injective
    apply Fin.ext
    exact Nat.add_left_cancel (Nat.nth_injective inf_primes he)
  · apply first_sum _ s _ cols
    rw [Finset.sum_comm]
    exact sum

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104157.main := by
  intro str build n hn
  let A := {k : ℕ | 1 ≤ k ∧ n ∣ winSum n k ∧ (winSum n k / n) % 2 = n % 2}
  have first : IsMagic n (sInf A) := by
    by_cases h : n = 5
    · subst n
      have h5 : 5 ∈ A := necessary hn five.1
      obtain ⟨hi,hd,hp⟩ := (show sInf A ∈ A from Nat.sInf_mem ⟨5,h5⟩)
      have key : sInf A = 5 := le_antisymm (Nat.sInf_le h5)
        (le_of_not_gt fun lt => five.2 _ hi lt hd hp)
      rw [key]
      exact five.1
    · have h6 : 6 ≤ n := by omega
      have ha : A.Nonempty := window h6 str
      obtain ⟨hk,hd,hp⟩ := (show sInf A ∈ A from Nat.sInf_mem ha)
      apply construct h6 hk hd hp _ build
      intro i hi hlt hdiv hpar
      exact (Nat.sInf_le (show i ∈ A from ⟨hi,hdiv,hpar⟩)).not_gt hlt
  have hex : ∃ k, IsMagic n k := ⟨_,first⟩
  have eq : sInf {k | IsMagic n k} = sInf A := by
    apply le_antisymm (Nat.sInf_le (show sInf A ∈ {k | IsMagic n k} from first))
    apply Nat.sInf_le
    exact necessary hn (Nat.sInf_mem (show {k | IsMagic n k}.Nonempty from hex))
  unfold a
  rw [if_pos hex,eq]

end
end OMA.R_oeis_a104157_R2
