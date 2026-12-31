import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1

namespace Erdos677_k6_150

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else gcdAux fuel b (a % b)

private lemma gcdAux_eq_of_le (a b : ℕ) (hb : b ≤ 200) : gcdAux 200 a b = Nat.gcd a b := by
  have hrec : ∀ fuel x y, y ≤ fuel → gcdAux fuel x y = Nat.gcd x y := by
    intro fuel
    induction fuel with
    | zero =>
      intro x y hy
      have hy0 : y = 0 := by omega
      subst hy0
      simp [gcdAux]
    | succ fuel ih =>
      intro x y hy
      unfold gcdAux
      split_ifs with h0
      · subst h0
        simp
      · have hlt' : x % y < y := Nat.mod_lt x (Nat.pos_of_ne_zero h0)
        rw [ih y (x % y) (by omega), Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]
  exact hrec 200 a b hb

private def lcmFast (a b : ℕ) : ℕ :=
  a / gcdAux 200 a b * b

private lemma lcmFast_eq (a b : ℕ) (hb : b ≤ 200) : lcmFast a b = Nat.lcm a b := by
  unfold lcmFast Nat.lcm
  rw [gcdAux_eq_of_le a b hb]
  exact Nat.div_mul_right_comm (Nat.gcd_dvd_left a b) b

private def lcm6 (m : ℕ) : ℕ :=
  lcmFast (lcmFast (lcmFast (lcmFast (lcmFast (m + 1) (m + 2)) (m + 3)) (m + 4)) (m + 5)) (m + 6)

private lemma lcmInterval_6_eq (m : ℕ) (hm : m ≤ 150) :
    Finset.lcmInterval m 6 = lcm6 m := by
  unfold Finset.lcmInterval
  have hset : Finset.Ioc m (m + 6) = {m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, id_eq, normalize_eq]
  change Nat.lcm (m + 1)
    (Nat.lcm (m + 2) (Nat.lcm (m + 3) (Nat.lcm (m + 4) (Nat.lcm (m + 5) (m + 6))))) = lcm6 m
  unfold lcm6
  rw [lcmFast_eq _ _ (by omega), lcmFast_eq _ _ (by omega), lcmFast_eq _ _ (by omega),
      lcmFast_eq _ _ (by omega), lcmFast_eq _ _ (by omega)]
  ac_rfl

private lemma nodup_hi : ((List.range 135).map (fun i => lcm6 (i + 16))).Nodup := by
  decide +kernel

private lemma small_lt : (List.range 16).all (fun n => lcm6 n < 7125300) = true := by
  decide +kernel

private lemma hi_ge : (List.range 131).all (fun i => 7125300 ≤ lcm6 (i + 20)) = true := by
  decide +kernel

private lemma small_pairs :
    (List.range 20).all (fun m =>
      (List.range 16).all (fun n => !(n + 6 ≤ m) || lcm6 m != lcm6 n)) = true := by
  decide +kernel

private lemma lcm6_ne {m n : ℕ} (hm : m ≤ 150) (hmn : n + 6 ≤ m) : lcm6 m ≠ lcm6 n := by
  by_cases hn : n < 16
  · by_cases hm20 : m < 20
    · have h1 := (List.all_eq_true.mp small_pairs) m (List.mem_range.mpr hm20)
      have h2 := (List.all_eq_true.mp h1) n (List.mem_range.mpr hn)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h2
      rcases h2 with hbad | hne
      · exact False.elim (hbad hmn)
      · exact hne
    · have hlt : lcm6 n < 7125300 :=
        of_decide_eq_true ((List.all_eq_true.mp small_lt) n (List.mem_range.mpr hn))
      have hge : 7125300 ≤ lcm6 m := by
        have h := (List.all_eq_true.mp hi_ge) (m - 20) (List.mem_range.mpr (by omega))
        have hsub : m - 20 + 20 = m := by omega
        rw [hsub] at h
        exact of_decide_eq_true h
      omega
  · intro heq
    have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp nodup_hi
    have hmeq : m - 16 = n - 16 := by
      apply hinj (m - 16) (List.mem_range.mpr (by omega)) (n - 16) (List.mem_range.mpr (by omega))
      have hm1 : m - 16 + 16 = m := by omega
      have hn1 : n - 16 + 16 = n := by omega
      rw [hm1, hn1]
      exact heq
    omega

end Erdos677_k6_150

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m n hm hmn _
  rw [Erdos677_k6_150.lcmInterval_6_eq m hm, Erdos677_k6_150.lcmInterval_6_eq n (by omega)]
  exact Erdos677_k6_150.lcm6_ne hm hmn
