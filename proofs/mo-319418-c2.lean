import OMAStatements.S_mo_319418_c2

namespace OMA_mo_319418_c2

open OMA.S_mo_319418_c2

/-- Cocircularity determinant of the points `(a, b)`, `(c, d)`, `(e, f)`, `(g, h)`. -/
def Q {R : Type*} [CommRing R] (a b c d e f g h : R) : R :=
  let s x y := x ^ 2 + y ^ 2 - (a ^ 2 + b ^ 2)
  (c - a) * ((f - b) * s g h - s e f * (h - b)) - (d - b) * ((e - a) * s g h - s e f * (g - a)) +
    s c d * ((e - a) * (h - b) - (f - b) * (g - a))

lemma cocirc {a b c d : ℤ × ℤ} (h : Cocircular4 a b c d) :
    Q a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 = 0 := by
  obtain ⟨x, y, r, ha, hb, hc, hd⟩ := h
  have e : ∀ q : ℤ × ℤ, ((q.1 : ℝ) - x) ^ 2 + ((q.2 : ℝ) - y) ^ 2 = r →
      (q.1 : ℝ) ^ 2 + q.2 ^ 2 - (a.1 ^ 2 + a.2 ^ 2) = 2 * x * (q.1 - a.1) + 2 * y * (q.2 - a.2) :=
    fun q h => by linear_combination h - ha
  rw [← Int.cast_eq_zero (α := ℝ)]
  simp only [Q]
  push_cast
  rw [e b hb, e c hc, e d hd]
  ring

lemma bound {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsValid n S) : S.card ≤ 2 * n := by
  simpa using Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (s := S)
    (t := Finset.Icc (1 : ℤ) n) (fun p hp => Finset.mem_Icc.mpr (hS.1 p hp).2.2) 2 fun y _ => by
      by_contra h
      obtain ⟨p, hp, q, hq, r, hr, x, y, z⟩ := Finset.two_lt_card.mp (not_le.mp h)
      rw [Finset.mem_filter] at hp hq hr
      exact hS.2.1 p hp.1 q hq.1 r hr.1 x y z (by simp [Collinear3, hp.2, hq.2, hr.2])

lemma mem {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsValid n S) : S.card ≤ g4 n :=
  le_csSup ⟨2 * n, fun _ ⟨_, hS, e⟩ => e ▸ bound hS⟩ ⟨_, hS, rfl⟩

lemma key {ι : Type*} {p n : ℕ} [Fact p.Prime] (hp : p ≤ n) (f g : ι → ZMod p) (T : Finset ι)
    (h1 : ∀ a ∈ T, ∀ b ∈ T, f a = f b → g a = g b → a = b)
    (h3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      (f b - f a) * (g c - g a) ≠ (g b - g a) * (f c - f a))
    (h4 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Q (f a) (g a) (f b) (g b) (f c) (g c) (f d) (g d) ≠ 0) :
    T.card ≤ g4 n := by
  let pt : ι → ℤ × ℤ := fun t => ((f t - 1).val + 1, (g t - 1).val + 1)
  have e1 : ∀ t, ((pt t).1 : ZMod p) = f t := by simp [pt]
  have e2 : ∀ t, ((pt t).2 : ZMod p) = g t := by simp [pt]
  rw [← Finset.card_image_of_injOn (f := pt) fun a ha b hb h =>
    h1 a ha b hb (by rw [← e1, h, e1]) (by rw [← e2, h, e2])]
  apply mem
  simp only [IsValid, Finset.forall_mem_image]
  refine ⟨fun t _ => ?_,
    fun a ha b hb c hc x y z h => h3 a ha b hb c hc (ne_of_apply_ne pt x) (ne_of_apply_ne pt y)
      (ne_of_apply_ne pt z) (by simpa [e1, e2] using congrArg (Int.cast : ℤ → ZMod p) h),
    fun a ha b hb c hc d hd x y z u v w h => h4 a ha b hb c hc d hd (ne_of_apply_ne pt x)
      (ne_of_apply_ne pt y) (ne_of_apply_ne pt z) (ne_of_apply_ne pt u) (ne_of_apply_ne pt v)
      (ne_of_apply_ne pt w) (by simpa [Q, e1, e2] using congrArg (Int.cast : ℤ → ZMod p) (cocirc h))⟩
  have := (f t - 1).val_lt
  have := (g t - 1).val_lt
  simp only [InGrid, pt]
  omega

lemma g4_le_two_mul (n : ℕ) : g4 n ≤ 2 * n :=
  csSup_le ⟨0, ∅, by simp [IsValid], rfl⟩ fun _ ⟨_, hS, e⟩ => e ▸ bound hS

lemma par {p n : ℕ} (hp : p.Prime) (hn : p ≤ n) : p ≤ 4 * g4 n := by
  have := Fact.mk hp
  have := hp.two_le
  set m := (p + 9) / 4 with hm
  have inj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range m) :=
    (CharP.natCast_injOn_Iio _ p).mono fun a ha => by
      simp at ha ⊢
      omega
  have sub : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, a ≠ b → (b : ZMod p) - a ≠ 0 :=
    fun a ha b hb h e => h (inj ha hb (sub_eq_zero.mp e).symm)
  have := key hn (fun t : ℕ => (t : ZMod p)) (fun t => (t : ZMod p) ^ 2) (Finset.range m)
    (fun a ha b hb h _ => inj ha hb h)
    (fun a ha b hb c hc x y z h => mul_ne_zero (mul_ne_zero (sub a ha b hb x) (sub a ha c hc y))
      (sub b hb c hc z) (by linear_combination h))
    (fun a ha b hb c hc d hd x y z u v w h => by
      have : ((a + b + c + d : ℕ) : ZMod p) ≠ 0 := by
        rw [Finset.mem_range] at ha hb hc hd
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      push_cast at this
      simp only [Q] at h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero this
        (sub a ha b hb x)) (sub a ha c hc y)) (sub a ha d hd z)) (sub b hb c hc u))
        (sub b hb d hd v)) (sub c hc d hd w) (by linear_combination h))
  rw [Finset.card_range] at this
  omega

lemma id_le_eight_mul_g4 (n : ℕ) : n ≤ 8 * g4 n := by
  by_cases hn : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · omega
    have : 1 ≤ g4 1 := mem (S := {(1, 1)}) (by simp [IsValid, InGrid])
    omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have := par hp (show p ≤ n by omega)
  omega

lemma prime_le_g4_of_mod_four_eq_one (p : ℕ) (hp : p.Prime) (hm : p % 4 = 1) : p ≤ g4 p := by
  have := Fact.mk hp
  obtain ⟨α, hα⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  simpa using key le_rfl (fun t : ZMod p => (t ^ 2 + t) / 2) (fun t => α * (t ^ 2 - t) / 2)
    Finset.univ (fun a _ b _ h h' => by grind)
    (fun a _ b _ c _ x y z h => by grind)
    (fun a _ b _ c _ d _ x y z u v w h => by
      unfold Q at h
      grind)

end OMA_mo_319418_c2

theorem OMA.solution : type_of% @OMA.S_mo_319418_c2.main :=
  ⟨OMA_mo_319418_c2.g4_le_two_mul,
   OMA_mo_319418_c2.id_le_eight_mul_g4,
   fun _ hp => OMA_mo_319418_c2.par hp le_rfl,
   OMA_mo_319418_c2.prime_le_g4_of_mod_four_eq_one⟩
