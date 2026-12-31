import OMAReductions.R_oeis_a247834_R2_H1_R1_H2_R1_H2_R1

/-!
A prime in the interval from the square root of p cubed, excluded,
to the square root of p squared times q, included.

For odd p from 601 through 1199 the table gives a prime r with
p³ < r² ≤ p²(p + 4). If both p and p + 2 are prime we also check
the sharper bound r² ≤ p²(p + 2). This covers every larger prime q.
Coprimality with 210 factorial excludes all possible small factors
of r because the table entries are below 210 squared.
-/

private def witnesses : List ℕ :=
  [14737, 14813, 14887, 14957, 15031, 15107, 15187, 15259, 15329, 15401,
   15493, 15551, 15629, 15727, 15787, 15859, 15937, 16007, 16087, 16183,
   16229, 16319, 16381, 16477, 16547, 16619, 16691, 16787, 16843, 16921,
   17011, 17077, 17159, 17231, 17317, 17383, 17467, 17539, 17623, 17707,
   17783, 17851, 17929, 18013, 18089, 18169, 18251, 18329, 18413, 18481,
   18583, 18661, 18731, 18803, 18899, 18959, 19051, 19121, 19207, 19289,
   19373, 19441, 19531, 19603, 19687, 19777, 19853, 19927, 20011, 20101,
   20173, 20261, 20341, 20431, 20507, 20593, 20663, 20747, 20849, 20921,
   21001, 21089, 21163, 21247, 21341, 21419, 21493, 21577, 21661, 21751,
   21839, 21911, 21997, 22079, 22171, 22247, 22343, 22433, 22501, 22613,
   22679, 22769, 22853, 22937, 23011, 23099, 23189, 23269, 23357, 23447,
   23531, 23623, 23719, 23789, 23869, 23957, 24043, 24133, 24223, 24317,
   24391, 24481, 24571, 24659, 24749, 24841, 24917, 25013, 25097, 25183,
   25301, 25357, 25447, 25537, 25621, 25717, 25799, 25889, 25981, 26083,
   26153, 26249, 26339, 26423, 26513, 26597, 26687, 26777, 26879, 26959,
   27059, 27143, 27239, 27329, 27407, 27509, 27611, 27689, 27773, 27883,
   27953, 28051, 28151, 28229, 28319, 28409, 28499, 28591, 28687, 28789,
   28867, 28961, 29059, 29147, 29243, 29333, 29423, 29527, 29611, 29717,
   29803, 29917, 29983, 30071, 30169, 30259, 30367, 30449, 30539, 30637,
   30727, 30829, 30931, 31013, 31121, 31219, 31307, 31387, 31481, 31583,
   31687, 31769, 31873, 31957, 32051, 32159, 32251, 32341, 32441, 32531,
   32633, 32749, 32831, 32917, 33013, 33107, 33203, 33301, 33403, 33493,
   33589, 33703, 33791, 33889, 33997, 34123, 34171, 34273, 34367, 34469,
   34583, 34667, 34757, 34871, 34961, 35051, 35149, 35251, 35353, 35447,
   35543, 35671, 35747, 35839, 35951, 36037, 36137, 36241, 36341, 36451,
   36541, 36637, 36739, 36833, 36943, 37039, 37139, 37243, 37337, 37441,
   37537, 37643, 37747, 37847, 37951, 38039, 38149, 38239, 38351, 38447,
   38543, 38651, 38747, 38851, 38953, 39079, 39157, 39293, 39359, 39461,
   39563, 39667, 39769, 39869, 39971, 40087, 40177, 40277, 40387, 40483,
   40591, 40693, 40801, 40897, 41011, 41113, 41213, 41333, 41443, 41519]

private def checked (r : ℕ) : Prop :=
  2 ≤ r ∧ r < 210 ^ 2 ∧ Nat.gcd r (Nat.factorial 210) = 1

private instance (r : ℕ) : Decidable (checked r) := by
  unfold checked
  infer_instance

private lemma checked_prime {r : ℕ} (hr : checked r) : r.Prime := by
  obtain ⟨lo, hi, hc⟩ := hr
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdiv
  have bound : Nat.sqrt r < 210 := Nat.sqrt_lt.mpr hi
  have hfac : d ∣ Nat.factorial 210 := Nat.dvd_factorial (by omega) (by omega)
  have h := Nat.dvd_gcd hdiv hfac
  rw [hc] at h
  have := Nat.dvd_one.mp h
  omega

set_option maxRecDepth 4096 in
private lemma verified : ∀ i : Fin 300,
    let p := 601 + 2 * i.val
    let r := witnesses.getD i.val 0
    checked r ∧ p ^ 3 < r * r ∧ r * r ≤ p ^ 2 * (p + 4) ∧
      (r * r ≤ p ^ 2 * (p + 2) ∨ p.minFac ≠ p ∨ (p + 2).minFac ≠ p + 2) := by
  decide +kernel

private lemma count_step {x r y : ℕ} (hr : r.Prime) (hx : x < r) (hy : r ≤ y) :
    x.primeCounting < y.primeCounting :=
  (Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hx)).trans_lt
    (Nat.count_strict_mono (p := Nat.Prime) hr (Nat.lt_succ_of_le hy))

theorem OMA.solution : OMA.R_oeis_a247834_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi hp hq _ hpq _
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  let i : Fin 300 := ⟨a - 300, by omega⟩
  have he : p = 601 + 2 * i.val := by
    dsimp [i]
    omega
  have hgap : 601 + 2 * i.val + 4 ≤ q ∨ q = 601 + 2 * i.val + 2 := by omega
  obtain ⟨hr, hlo', hwide, htwin⟩ := verified i
  rw [he] at hp ⊢
  refine count_step (checked_prime hr) (Nat.sqrt_lt.mpr hlo') (Nat.le_sqrt.mpr ?_)
  rcases hgap with h | hqeq
  · exact hwide.trans (Nat.mul_le_mul_left _ h)
  · rw [hqeq] at hq ⊢
    rcases htwin with h | h | h
    · exact h
    · exact (h (Nat.prime_def_minFac.mp hp).2).elim
    · exact (h (Nat.prime_def_minFac.mp hq).2).elim
