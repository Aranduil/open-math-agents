import OMAStatements.S_oeis_a392116

-- Reduction oeis-a392116.R2 of A392116: a(n) = f(n+1) - f(n), where f(n) = floor(prime(n)/5).
-- Credit: @hafidh561
-- The base cases m < 32 are proved here from explicit consecutive prime pairs (up to 6034393);
-- only the tail k >= 16 of the two prime-gap families is left as a hypothesis.
-- Reuses the `consecutive` argument of the merged reduction oeis-a392116.R1.

namespace OMA.R_oeis_a392116_R2

open OMA.S_oeis_a392116

/-- Consecutive prime pairs realizing gaps divisible by ten, from 160 on. -/
def H1 : Prop := ∀ k : ℕ, 16 ≤ k → ∃ p : ℕ, p.Prime ∧ (p+10*k).Prime ∧
  ∀ q : ℕ, p < q → q < p+10*k → ¬ q.Prime

/-- Consecutive prime pairs realizing gaps four modulo ten, from 160 on. -/
def H2 : Prop := ∀ k : ℕ, 16 ≤ k → ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (p+10*k+4).Prime ∧
  ∀ q : ℕ, p < q → q < p+10*k+4 → ¬ q.Prime

lemma consecutive {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (empty : ∀ q : ℕ, p < q → q < r → ¬ q.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = r/5 - p/5 := by
  let i := Nat.count Nat.Prime p
  have h0 : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl : p < Nat.nth Nat.Prime (i+1) := h0 ▸ hmono (Nat.lt_succ_self i)
  have hu : Nat.nth Nat.Prime (i+1) ≤ r := by
    rw [← Nat.nth_count hr]
    apply hmono.monotone
    have hi : i < Nat.count Nat.Prime r := by
      apply hmono.lt_iff_lt.mp
      rwa [h0,Nat.nth_count hr]
    omega
  have he : Nat.nth Nat.Prime (i+1) = r := by
    by_contra h
    exact empty _ hl (by omega) (Nat.prime_nth_prime _)
  exact ⟨i+1,by omega,by simp [a,he,h0]⟩

/-- The base cases m < 32, from explicit consecutive prime pairs. -/
lemma base : ∀ m : ℕ, m < 32 → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm
  interval_cases m
  · exact ⟨1, by decide, by norm_num [a, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]⟩
  · exact ⟨2, by decide, by norm_num [a, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 89) (r := 97) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 113) (r := 127) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 523) (r := 541) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1129) (r := 1151) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 4297) (r := 4327) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1327) (r := 1361) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 16141) (r := 16183) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 15683) (r := 15727) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 25471) (r := 25523) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 19609) (r := 19661) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 34061) (r := 34123) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 89689) (r := 89753) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 31397) (r := 31469) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 212701) (r := 212777) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 188029) (r := 188107) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 155921) (r := 156007) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 404851) (r := 404941) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 360653) (r := 360749) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 396733) (r := 396833) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1098847) (r := 1098953) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 370261) (r := 370373) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 492113) (r := 492227) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1349533) (r := 1349651) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1671781) (r := 1671907) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1357201) (r := 1357333) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 1561919) (r := 1562051) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 3826019) (r := 3826157) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 6034247) (r := 6034393) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 2010733) (r := 2010881) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
  · obtain ⟨n, hn, ha⟩ := consecutive (p := 4652353) (r := 4652507) (by norm_num) (by norm_num) (by norm_num) (by
      intro q h1 h2
      interval_cases q <;> norm_num)
    exact ⟨n, hn, by norm_num at ha ⊢; omega⟩
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392116.main := by
  intro evenGap oddGap m
  by_cases hm : m < 32
  · exact base m hm
  · push_neg at hm
    let k := m/2
    have hk : 16 ≤ k := by dsimp [k]; omega
    by_cases e : m%2 = 0
    · obtain ⟨p,hp,hr,empty⟩ := evenGap k hk
      obtain ⟨n,hn,ha⟩ := consecutive hp hr (by omega) empty
      exact ⟨n,hn,by dsimp [k] at ha; omega⟩
    · obtain ⟨p,hp5,hp,hr,empty⟩ := oddGap k hk
      obtain ⟨n,hn,ha⟩ := consecutive hp hr (by omega) empty
      have hres : p%5 ≠ 0 := by
        intro h
        have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
          (Nat.dvd_of_mod_eq_zero h)
        omega
      exact ⟨n,hn,by dsimp [k] at ha; omega⟩

end OMA.R_oeis_a392116_R2
