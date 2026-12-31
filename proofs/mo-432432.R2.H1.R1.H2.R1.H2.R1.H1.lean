import OMAReductions.R_mo_432432_R2_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

-- Extend the quadratic-factor argument of proofs/mo-432432.R2.H1.R1.H1.R1.H1.lean.
-- The exceptional value 314 is excluded by the factor 5 of z+1.
private theorem exception (z d a b : ℕ) (hd : d = 1 ∨ d = 3)
    (he : (z+1)*d = a^2*b^3) : z ≠ 314 := by
  intro hz
  subst z
  have hp : Nat.Prime 5 := by decide
  have ht : 5 ∣ a^2*b^3 := by rw [← he]; exact dvd_mul_of_dvd_left (by decide) _
  have hu : 5^2 ∣ a^2*b^3 := by
    rcases hp.dvd_mul.mp ht with h | h
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
        (pow_dvd_pow b (by decide : 2 ≤ 3))) _
  rw [← he] at hu
  rcases hd with rfl | rfl <;> omega

set_option maxHeartbeats 7000000 in
private theorem factorOnce (z : ℕ) (lo : 300 < z) (hi : z ≤ 600) (ne : z ≠ 314) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ z^2+1-z ∧ ¬ q^2 ∣ z^2+1-z := by
  interval_cases z
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨157, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨95791, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨1993, by norm_num, by decide⟩
  · exact (ne rfl).elim
  · exact ⟨98911, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨33391, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨139, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨229, by norm_num, by decide⟩
  · exact ⟨307, by norm_num, by decide⟩
  · exact ⟨35317, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨283, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨108571, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨110557, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨113233, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨117307, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨118681, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨121453, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨123553, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨103, by norm_num, by decide⟩
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨127807, by norm_num, by decide⟩
  · exact ⟨42841, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨769, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨331, by norm_num, by decide⟩
  · exact ⟨229, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨103, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨136531, by norm_num, by decide⟩
  · exact ⟨45757, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨139, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨47251, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨143263, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨145543, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨147073, by norm_num, by decide⟩
  · exact ⟨163, by norm_num, by decide⟩
  · exact ⟨49537, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨50311, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨109, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨154057, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨156421, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨158803, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨162007, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨163621, by norm_num, by decide⟩
  · exact ⟨164431, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨211, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨55897, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨313, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨171811, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨173473, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨79, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨151, by norm_num, by decide⟩
  · exact ⟨59221, by norm_num, by decide⟩
  · exact ⟨3643, by norm_num, by decide⟩
  · exact ⟨97, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨181903, by norm_num, by decide⟩
  · exact ⟨60919, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨163, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨188791, by norm_num, by decide⟩
  · exact ⟨189661, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨277, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨421, by norm_num, by decide⟩
  · exact ⟨65269, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨200257, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨97, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨205663, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨207481, by norm_num, by decide⟩
  · exact ⟨208393, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨70687, by norm_num, by decide⟩
  · exact ⟨373, by norm_num, by decide⟩
  · exact ⟨409, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨337, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨103, by norm_num, by decide⟩
  · exact ⟨73477, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨74419, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨75367, by norm_num, by decide⟩
  · exact ⟨227053, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨109, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨157, by norm_num, by decide⟩
  · exact ⟨463, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨239611, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨81181, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨245521, by norm_num, by decide⟩
  · exact ⟨82171, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨250501, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨199, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨1759, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨87211, by norm_num, by decide⟩
  · exact ⟨262657, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨88237, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨89269, by norm_num, by decide⟩
  · exact ⟨268843, by norm_num, by decide⟩
  · exact ⟨73, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨283, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨276151, by norm_num, by decide⟩
  · exact ⟨92401, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨281431, by norm_num, by decide⟩
  · exact ⟨282493, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨284623, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨61, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨288907, by norm_num, by decide⟩
  · exact ⟨96661, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨292141, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨337, by norm_num, by decide⟩
  · exact ⟨97, by norm_num, by decide⟩
  · exact ⟨163, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨304153, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨102121, by norm_num, by decide⟩
  · exact ⟨307471, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨103231, by norm_num, by decide⟩
  · exact ⟨6343, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨104347, by norm_num, by decide⟩
  · exact ⟨314161, by norm_num, by decide⟩
  · exact ⟨103, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨320923, by norm_num, by decide⟩
  · exact ⟨322057, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨6619, by norm_num, by decide⟩
  · exact ⟨271, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨327757, by norm_num, by decide⟩
  · exact ⟨67, by norm_num, by decide⟩
  · exact ⟨110017, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨335821, by norm_num, by decide⟩
  · exact ⟨112327, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨339307, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨341641, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨114661, by norm_num, by decide⟩
  · exact ⟨547, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨115837, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨181, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨163, by norm_num, by decide⟩
  · exact ⟨13, by norm_num, by decide⟩
  · exact ⟨43, by norm_num, by decide⟩
  · exact ⟨19, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨139, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro z d a b M lo hi _ hd _ _ _ he eq _
  obtain ⟨q,hp,large,hq,once⟩ := factorOnce z lo hi (exception z d a b hd he)
  have hn : z^2 + 1 - z = M*d := by rw [← eq, Nat.add_sub_cancel]
  rw [hn] at hq once
  have nd : ¬ q ∣ d := by
    intro h
    have := Nat.le_of_dvd (show 0 < d by omega) h
    omega
  have dvdM := (hp.dvd_mul.mp hq).resolve_right nd
  have simple : ¬ q^2 ∣ M := fun h => once (dvd_mul_of_dvd_left h d)
  intro s t _ h _ _ _
  subst M
  refine ⟨q, hp, ?_, ?_⟩
  · rcases hp.dvd_mul.mp dvdM with hs | ht
    · exact hs
    · have hd2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow ht) 2
      exact (simple (hd2.trans ((pow_dvd_pow t (by decide : 2 ≤ 2)).trans (dvd_mul_left _ s)))).elim
  · exact fun hs => simple (dvd_mul_of_dvd_left hs _)
