import OMAStatements.S_mo_403619
/-!
MO403619. Credit: qtyan0721 (AI-assisted).
The finite threshold is 3^14. Above it, an exceptional abc-quality branch
and a bounded modular reconstruction branch replace parity splitting.
No assumed abc inequality is used. Each putative solution of the latter
branch has a unique primitive pair for fixed P,Q,M in the indicated box.
The two modular coordinates are rad(a) and rad(b), not the full summands.
-/
namespace OMA.R_mo_403619_R2
open OMA.S_mo_403619

def H1 : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → a+b=c → Nat.Coprime a b → c ≤ 4782969 →
    ¬ (rad a ^ 4 ≤ a ∧ rad b ^ 4 ≤ b ∧ rad c ^ 4 ≤ c)

def H2 : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → a+b=c → Nat.Coprime a b → 4782969 < c →
    rad (a*b*c)^7 < c^4 → rad a ^ 4 ≤ a → rad b ^ 4 ≤ b → c < rad c ^ 4

def H3 : Prop :=
  ∀ P Q M x y : ℕ, 0 < P → 0 < Q → 0 < M →
    M.Coprime P → (P*x).Coprime (Q*y) → 5 ≤ x → 5 ≤ y →
    rad x = x → rad y = y → rad P ∣ x → rad Q ∣ y →
    x^3 ≤ P → y^3 ≤ Q → 2 * (max x y)^2 < M →
    4782969 < P*x+Q*y → P*x+Q*y ≤ x^14 → P*x+Q*y ≤ y^14 →
    M ∣ P*x+Q*y →
    let z := (P*x+Q*y)/M
    5 ≤ z → rad z = z → rad M ∣ z → P*x+Q*y ≤ z^14 → M < z^3

/-- Each modulus and coefficient pair in H3 has at most one primitive candidate. -/
theorem unique_pair {P Q M x y s t : ℕ} (hm : M.Coprime P)
    (hy : 0 < y) (ht : 0 < t) (hxy : x.Coprime y) (hst : s.Coprime t)
    (b : 2*(max x y)^2 < M) (b' : 2*(max s t)^2 < M)
    (d : M ∣ P*x+Q*y) (d' : M ∣ P*s+Q*t) : x=s ∧ y=t := by
  have e : (P*x+Q*y)*t ≡ (P*s+Q*t)*y [MOD M] :=
    (Nat.modEq_zero_iff_dvd.mpr (d.mul_right t)).trans
      (Nat.modEq_zero_iff_dvd.mpr (d'.mul_right y)).symm
  rw [add_mul, add_mul, mul_assoc P, mul_assoc P, show Q*t*y=Q*y*t by ring] at e
  have h := Nat.ModEq.cancel_left_of_coprime hm.gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ e)
  have bd : max x y * max s t < M := by
    rcases le_total (max x y) (max s t) with l|l
    · nlinarith only [b',Nat.mul_le_mul_right (max s t) l]
    · nlinarith only [b,Nat.mul_le_mul_left (max x y) l]
  have eq := h.eq_of_lt_of_lt ((Nat.mul_le_mul (le_max_left x y) (le_max_right s t)).trans_lt bd)
    ((Nat.mul_le_mul (le_max_left s t) (le_max_right x y)).trans_lt
      (by rw [mul_comm]; exact bd))
  have u : y ∣ t := hxy.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left _ _)
  have v : t ∣ y := hst.symm.dvd_of_dvd_mul_left (by rw [←eq]; exact dvd_mul_left _ _)
  have hyt := Nat.dvd_antisymm u v
  subst t
  exact ⟨Nat.eq_of_mul_eq_mul_right hy eq,rfl⟩

theorem ap_bound {n : ℕ} (hn : 0 < n) (h : 4 ≤ ap n) :
    (rad n : ℝ)^4 ≤ n := by
  unfold ap at h
  have hr : 1 < rad n := by
    by_contra! h'
    have cases : rad n = 0 ∨ rad n = 1 := by omega
    rcases cases with h0 | h1
    · norm_num [h0] at h
    · norm_num [h1] at h
  have hr' : (1:ℝ) < rad n := by exact_mod_cast hr
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  norm_num
  exact (le_div_iff₀ (Real.log_pos hr')).mp h

theorem rad_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rad (a*b) ≤ rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  apply Nat.le_mul_of_pos_right
  exact Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1).pos

theorem ap_to_test {n : ℕ} (hp : 0 < n) (h : 4 ≤ ap n) : 2 ≤ n ∧ rad n ^ 4 ≤ n := by
  constructor
  · by_contra! hn
    have eq : n = 1 := by omega
    norm_num [eq,ap] at h
  · exact_mod_cast ap_bound hp h

theorem scale74 {c R x y r : ℕ} (hc : 0 < c) (h : c^4 ≤ R^7)
    (hs : R ≤ r*x*y) (h1 : x^4 ≤ c) (h2 : y^4 ≤ c) : c ≤ r^14 := by
  have hxy : (x*y)^2 ≤ c := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = x^4*y^4 := by ring
      _ ≤ c*c := Nat.mul_le_mul h1 h2
      _ = c^2 := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < c^7 by positivity)
  calc
    _ = (c^4)^2 := by ring
    _ ≤ (R^7)^2 := Nat.pow_le_pow_left h _
    _ ≤ ((r*x*y)^7)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hs _) _
    _ = r^14 * ((x*y)^2)^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _)

theorem rad_down {n m : ℕ} (hn : 0 < n) (hd : m ∣ n) : rad m ∣ rad n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn.ne')


theorem rad_fixed (n : ℕ) : rad (rad n) = rad n := by
  unfold rad
  rw [Nat.primeFactors_prod_primeFactors]

theorem five {n c : ℕ} (lc : 4782969 < c) (h : c ≤ rad n ^ 14) : 5 ≤ rad n := by
  have ht : 3 < rad n := (Nat.pow_lt_pow_iff_left (by decide : 14 ≠ 0)).mp (lc.trans_le h)
  by_contra! hh
  have hid := rad_fixed n
  rw [show rad n = 4 by omega] at hid
  have hr : rad 4 = 2 := by
    change rad (2^2) = 2
    unfold rad
    rw [Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0), Nat.prime_two.primeFactors]
    simp
  omega

theorem factor {n : ℕ} (hn : 0 < n) (h : rad n ^ 4 ≤ n) (hr : 5 ≤ rad n) :
    ∃ P : ℕ, 0 < P ∧ P * rad n = n ∧ rad P ∣ rad n ∧ rad n ^ 3 ≤ P := by
  obtain ⟨P,hP⟩ : rad n ∣ n := Nat.prod_primeFactors_dvd n
  have hpn : P ∣ n := Dvd.intro_left _ hP.symm
  refine ⟨P,Nat.pos_of_dvd_of_pos hpn hn,(Nat.mul_comm _ _).trans hP.symm,rad_down hn hpn,?_⟩
  exact Nat.le_of_mul_le_mul_left (by rw [←hP, ←pow_succ']; exact h) (by omega : 0 < rad n)

theorem short_box {X z M : ℕ} (hx : 5 ≤ X) (hx4 : X^4 ≤ M*z)
    (hz4 : z^4 ≤ M*z) : 2*X^2 < M := by
  let u := max X z
  have hu : 5 ≤ u := le_trans hx (le_max_left _ _)
  have hz' : z ≤ u := le_max_right _ _
  have hx' : X ≤ u := le_max_left _ _
  have hu4 : u^4 ≤ M*z := by
    unfold u
    rcases le_total X z with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply Nat.lt_of_mul_lt_mul_right
  calc
    2*X^2*z ≤ 2*u^2*u := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx' _)) hz'
    _ = 2*u^3 := by ring
    _ < u*u^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = u^4 := by ring
    _ ≤ _ := hu4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_403619.main := by
  intro finite exceptional modular a b c ha hb he hg h
  have hc : 0 < c := by omega
  have cop : a.Coprime b := hg
  obtain ⟨ha2,ta⟩ := ap_to_test ha h.1
  obtain ⟨hb2,tb⟩ := ap_to_test hb h.2.1
  have tc := (ap_to_test hc h.2.2).2
  by_cases le : c ≤ 4782969
  · exact finite a b c ha2 hb2 he cop le ⟨ta,tb,tc⟩
  have lc := lt_of_not_ge le
  by_cases eq : rad (a*b*c)^7 < c^4
  · exact (exceptional a b c ha2 hb2 he cop lc eq ta tb).not_ge tc
  have q := le_of_not_gt eq
  have prod := (rad_mul_le (Nat.mul_pos ha hb) hc).trans
    (Nat.mul_le_mul_right _ (rad_mul_le ha hb))
  have ta' := ta.trans (show a ≤ c by omega)
  have tb' := tb.trans (show b ≤ c by omega)
  have A := scale74 hc q prod tb' tc
  have B : c ≤ rad b ^ 14 := scale74 hc q (prod.trans_eq (by ring)) ta' tc
  have C : c ≤ rad c ^ 14 := scale74 hc q (prod.trans_eq (by ring)) ta' tb'
  have ax := five lc A
  have byy := five lc B
  have cz := five lc C
  obtain ⟨P,hP,pa,dp,px⟩ := factor ha ta ax
  obtain ⟨Q,hQ,qb,dq,qy⟩ := factor hb tb byy
  obtain ⟨M,hM,mc,dm,mz⟩ := factor hc tc cz
  have H : M.Coprime P := by
    have hca : c.Coprime a := by rw [←he,Nat.coprime_self_add_left]; exact cop.symm
    exact (hca.of_dvd_left (Dvd.intro _ mc)).of_dvd_right (Dvd.intro _ pa)
  have u4 : (max (rad a) (rad b))^4 ≤ M * rad c := by
    rw [mc]
    rcases le_total (rad a) (rad b) with l|l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  have short := short_box (M:=M) (z:=rad c) (X:=max (rad a) (rad b)) (le_trans ax (le_max_left _ _)) u4 (by rw [mc]; exact tc)
  have sum : P*rad a+Q*rad b=c := by rw [pa,qb,he]
  have cp : (P*rad a).Coprime (Q*rad b) := by rwa [pa,qb]
  have d : M ∣ P*rad a+Q*rad b := by rw [sum]; exact Dvd.intro _ mc
  have bad := modular P Q M (rad a) (rad b) hP hQ hM H cp ax byy
    (rad_fixed _) (rad_fixed _) dp dq px qy short (by rwa [sum]) (by rwa [sum]) (by rwa [sum]) d
  simp only [sum, Nat.div_eq_of_eq_mul_right hM mc.symm] at bad
  exact (bad cz (rad_fixed _) dm C).not_ge mz

end OMA.R_mo_403619_R2
