import OMAReductions.R_oeis_a309791_R3

namespace ChainSeparation

def gain (i : ℕ) : ℚ := (2 : ℚ) ^ ((i + 2) / 2 + 2) / 3 ^ ((i + 3) / 2)

theorem gain_pos (i : ℕ) : 0 < gain i := by
  unfold gain
  positivity

theorem gain_add_two (i : ℕ) : gain (i + 2) = (2 / 3 : ℚ) * gain i := by
  have h₂ : (i + 2 + 2) / 2 + 2 = ((i + 2) / 2 + 2) + 1 := by omega
  have h₃ : (i + 2 + 3) / 2 = (i + 3) / 2 + 1 := by omega
  unfold gain
  rw [h₂, h₃, pow_succ, pow_succ]
  field_simp (disch := positivity)
  ring

theorem gain_grow_le {i : ℕ} (hi : i ∈ ({0, 2, 4} : Finset ℕ)) :
    gain i ≤ 8 / 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> norm_num [gain]

theorem gain_excluded_le {i : ℕ} (hi : i ∉ ({0, 2, 4} : Finset ℕ))
    (hj : i ∉ ({1, 3, 5, 6, 8} : Finset ℕ)) : gain i ≤ 256 / 729 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i ≤ 10
    · interval_cases i <;> norm_num [gain] at *
    · have heq : i - 2 + 2 = i := by omega
      have hprev : gain (i - 2) ≤ 256 / 729 := by
        apply ih (i - 2) (by omega)
        all_goals omega
      rw [← heq, gain_add_two]
      calc
        (2 / 3 : ℚ) * gain (i - 2) ≤ (2 / 3) * (256 / 729) :=
          mul_le_mul_of_nonneg_left hprev (by norm_num)
        _ ≤ 256 / 729 := by norm_num

theorem gain_nongrow_le {i : ℕ} (hi : i ∉ ({0, 2, 4} : Finset ℕ)) :
    gain i ≤ 8 / 9 := by
  by_cases hj : i ∈ ({1, 3, 5, 6, 8} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num [gain]
  · exact (gain_excluded_le hi hj).trans (by norm_num)

private theorem gain_prod_le_pow {t : List ℕ} {c : ℚ} (hc : 0 ≤ c)
    (ht : ∀ i ∈ t, gain i ≤ c) : (t.map gain).prod ≤ c ^ t.length := by
  induction t with
  | nil => simp
  | cons i t ih =>
    have hi := ht i (List.mem_cons_self ..)
    have hp := ih fun j hj => ht j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact (mul_le_mul_of_nonneg_left hp (gain_pos i).le).trans
      (mul_le_mul_of_nonneg_right hi (pow_nonneg hc _))

private theorem gain_prod_le_of_mem {t : List ℕ} {i : ℕ}
    (hi : i ∈ t) (ht : ∀ j ∈ t, gain j ≤ 1) : (t.map gain).prod ≤ gain i := by
  induction t with
  | nil => simp at hi
  | cons j t ih =>
    have htail : ∀ k ∈ t, gain k ≤ 1 := fun k hk => ht k (List.mem_cons_of_mem j hk)
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hmem
    · have hp : (t.map gain).prod ≤ 1 := by
        simpa using gain_prod_le_pow (c := 1) (by norm_num) htail
      simpa using mul_le_mul_of_nonneg_left hp (gain_pos i).le
    · calc
        gain j * (t.map gain).prod ≤ gain j * gain i :=
          mul_le_mul_of_nonneg_left (ih hmem htail) (gain_pos j).le
        _ ≤ 1 * gain i :=
          mul_le_mul_of_nonneg_right (ht j (List.mem_cons_self ..)) (gain_pos i).le
        _ = gain i := one_mul _

theorem shape {a : ℕ} {t : List ℕ} (ha : a ∈ ({0, 2, 4} : Finset ℕ))
    (ht : ∀ i ∈ t, i ∉ ({0, 2, 4} : Finset ℕ))
    (h : 1 < gain a * (t.map gain).prod) :
    t.length ≤ 8 ∧ ∀ i ∈ t, i ∈ ({1, 3, 5, 6, 8} : Finset ℕ) := by
  have ha' := gain_grow_le ha
  have ht' : ∀ i ∈ t, gain i ≤ 8 / 9 := fun i hi => gain_nongrow_le (ht i hi)
  constructor
  · by_contra! hlen
    have hpow : (8 / 9 : ℚ) ^ t.length ≤ (8 / 9) ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    apply h.not_ge
    calc
      gain a * (t.map gain).prod ≤ gain a * (8 / 9) ^ 9 :=
        mul_le_mul_of_nonneg_left
          ((gain_prod_le_pow (by norm_num) ht').trans hpow) (gain_pos a).le
      _ ≤ (8 / 3) * (8 / 9) ^ 9 := mul_le_mul_of_nonneg_right ha' (by norm_num)
      _ ≤ 1 := by norm_num
  · intro i hi
    by_contra hbad
    have hti := gain_prod_le_of_mem hi (fun j hj => (ht' j hj).trans (by norm_num))
    apply h.not_ge
    calc
      gain a * (t.map gain).prod ≤ gain a * (256 / 729) :=
        mul_le_mul_of_nonneg_left (hti.trans (gain_excluded_le (ht i hi) hbad)) (gain_pos a).le
      _ ≤ (8 / 3) * (256 / 729) := mul_le_mul_of_nonneg_right ha' (by norm_num)
      _ ≤ 1 := by norm_num

end ChainSeparation
namespace ChainSeparation
open OMA.S_oeis_a309791

def rate (i : ℕ) : ℚ := 2^((i+2)/2+2) / 3^((i+3)/2)
private def W (x : ℕ) : ℚ := 24*x-9

def letters (f : ℕ → ℕ) (s n : ℕ) : List ℕ := (List.range n).map (fun j => f (s+j))

private theorem trans_weight {i x y : ℕ} (h : MapsTo i x y) : W y+1=rate i*W x := by
  obtain ⟨hx,hy,he⟩ := h
  have eq := congrArg (fun n : ℕ => (n : ℚ)) he
  push_cast [Nat.cast_sub (show 2 ≤ 6*y by omega),Nat.cast_sub (show 9 ≤ 24*x by omega)] at eq
  rw [rate,div_mul_eq_mul_div,eq_div_iff (by positivity),pow_add]; unfold W
  linear_combination 4*eq

private theorem positive_word (f x : ℕ → ℕ) (h : ∀ j, MapsTo (f j) (x j) (x (j+1)))
    (s n : ℕ) (hn : 0<n) (hxy : x s ≤ x (s+n)) : 1 < ((letters f s n).map rate).prod := by
  have bound (k : ℕ) : W (x (s+k)) + (if k=0 then 0 else 1) ≤ ((letters f s k).map rate).prod*W (x s) := by
    induction k with
    | zero => simp [letters]
    | succ k ih =>
      have g : 0 < rate (f (s+k)) := by unfold rate; positivity
      have hk : W (x (s+k)) ≤ ((letters f s k).map rate).prod*W (x s) := by split at ih <;> linarith
      have hh := mul_le_mul_of_nonneg_left hk g.le
      simp only [Nat.succ_ne_zero,if_false]; rw [← Nat.add_assoc s k 1,trans_weight (h (s+k))]
      simpa [letters,List.range_succ,mul_assoc,mul_comm,mul_left_comm] using hh
  have b := bound n; rw [if_neg hn.ne'] at b
  have hx : 0 < W (x s) := by
    have hq : (1:ℚ) ≤ x s := by exact_mod_cast (h s).1
    unfold W; linarith
  have hh : W (x s) ≤ W (x (s+n)) := by unfold W; gcongr
  exact (mul_lt_mul_iff_left₀ hx).mp (show 1*W (x s) < _ by linarith)

private theorem minimum_tail (x : ℕ → ℕ) (N : ℕ) : ∃ s ≥ N, ∀ t ≥ N, x s ≤ x t := by
  classical
  have h : ∃ v, ∃ s ≥ N, x s = v := ⟨x N,N,le_rfl,rfl⟩
  obtain ⟨s,hs,he⟩ := Nat.find_spec h
  exact ⟨s,hs,fun t ht => he ▸ Nat.find_min' h ⟨t,ht,rfl⟩⟩

theorem profitable_returns (f x : ℕ → ℕ) (h : ∀ j, MapsTo (f j) (x j) (x (j+1)))
    (hc : ∀ i, 1 < rate i → i ∈ ([0,2,4] : List ℕ)) (N : ℕ) :
    ∃ s n : ℕ, N ≤ s ∧ f s ∈ ([0,2,4] : List ℕ) ∧ f (s+1+n) ∈ ([0,2,4] : List ℕ) ∧
      (∀ j < n, f (s+1+j) ∉ ([0,2,4] : List ℕ)) ∧
      1 < rate (f s)*((letters f (s+1) n).map rate).prod ∧ ∀ j, x s ≤ x (s+j) := by
  classical
  have grow (s : ℕ) (hs : x s ≤ x (s+1)) : f s ∈ ([0,2,4] : List ℕ) := by
    apply hc; simpa [letters] using positive_word f x h s 1 (by decide) hs
  obtain ⟨s,hs,hmin⟩ := minimum_tail x N
  obtain ⟨u,hu,hmu⟩ := minimum_tail x (s+1)
  have ex : ∃ j, f (s+1+j) ∈ ([0,2,4] : List ℕ) := by
    refine ⟨u-(s+1),?_⟩; rw [show s+1+(u-(s+1))=u by omega]; exact grow u (hmu _ (by omega))
  let n := Nat.find ex
  refine ⟨s,n,hs,grow s (hmin _ (by omega)),Nat.find_spec ex,fun j hj => Nat.find_min ex hj,?_,fun j => hmin _ (by omega)⟩
  have hgain := positive_word f x h s (n+1) (by omega) (hmin _ (by omega))
  unfold letters at hgain ⊢; rw [List.range_succ_eq_map] at hgain
  simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hgain

end ChainSeparation
open ChainSeparation in
theorem OMA.solution : OMA.R_oeis_a309791_R3.H2 := by
  intro f x h N
  have hc (i : ℕ) (hi : 1 < rate i) : i ∈ ([0,2,4] : List ℕ) := by
    by_contra hn
    have hng : i ∉ ({0,2,4} : Finset ℕ) := by simpa using hn
    have hb := gain_nongrow_le hng
    change 1 < gain i at hi
    linarith
  obtain ⟨s,n,hs,ha,hnext,ht,hp,hm⟩ := profitable_returns f x h hc N
  let t := letters f (s+1) n
  have hn : ∀ i ∈ t, i ∉ ({0,2,4} : Finset ℕ) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    simpa using ht j (List.mem_range.mp hj)
  have hshape := shape (a := f s) (t := t) (by simpa using ha) hn hp
  refine ⟨s,n,hs,⟨by simpa using ha,hshape.1,?_,hp⟩,by simpa using hnext,hm⟩
  intro i hi
  simpa using hshape.2 i hi
