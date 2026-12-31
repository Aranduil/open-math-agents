import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1

/-!
In this branch put X = 2^a * 3^b. We first exclude 11 ∣ X + 1 using
the exact number of prime divisors, then exclude fifth powers using
primality at X − 4. The resulting sieve eliminates a = 187 and 247
and leaves only ten pairs (a, b mod 360). A separate bounded check
on those progressions excludes every b up to 100000.
-/
namespace OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1_H2_R1
open OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1

/-- Any product of powers of 7 and 11 congruent to 1 modulo 24
has both exponents even. -/
lemma squareOfSevenEleven {n : ℕ} (hc : n.primeFactors.card = 2)
    (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h24 : n ≡ 1 [MOD 24]) : ∃ x : ℕ, x^2 = n := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ (0 ≡ 1 [MOD 24])) h24
  have he : n.primeFactors = {7,11} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h7, hn⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h11, hn⟩
    · rw [hc]
      decide
  have hf := Nat.prod_primeFactors_pow_factorization hn
  rw [he, Finset.prod_insert (by decide), Finset.prod_singleton] at hf
  let u := n.factorization 7
  let v := n.factorization 11
  change n = 7^u * 11^v at hf
  have hr := (period (show 7^2 ≡ 1 [MOD 24] by decide) u).mul
    (period (show 11^2 ≡ 1 [MOD 24] by decide) v)
  rw [← hf] at hr
  have hm := hr.symm.trans h24
  have ev : u%2 = 0 ∧ v%2 = 0 := by
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with hu|hu <;>
      rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with hv|hv <;>
      rw [hu,hv] at hm ⊢ <;> first | decide | exact False.elim ((by decide : ¬ _) hm)
  refine ⟨7^(u/2) * 11^(v/2), ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, show u/2*2 = u by omega, show v/2*2 = v by omega, ← hf]

lemma avoidEleven {a b : ℕ} (ha : 151 ≤ a) (ha' : a%12=7) (hb : b%12=7)
    (hc : (2^a*3^b+1).primeFactors.card = 2) : ¬ 11 ∣ 2^a*3^b+1 := by
  intro h11
  have h7 := ((period (show 2^12 ≡ 1 [MOD 7] by decide) a).mul
    (period (show 3^12 ≡ 1 [MOD 7] by decide) b)).add_right 1
  rw [ha',hb] at h7
  have hd : 7 ∣ 2^a*3^b+1 := (h7.dvd_iff (dvd_refl 7)).mpr (by decide)
  have ht : 24 ∣ 2^a*3^b := Nat.mul_dvd_mul
    (pow_dvd_pow 2 (show 3 ≤ a by omega)) (pow_dvd_pow 3 (show 1 ≤ b by omega))
  have hm : 2^a*3^b+1 ≡ 1 [MOD 24] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd ht]
  obtain ⟨x,hx⟩ := squareOfSevenEleven hc hd h11 hm
  exact noSquare (u:=a) (v:=b) (x:=x) (by omega) (Or.inr hx)

lemma avoidFifth {a b : ℕ} (ha : 151 ≤ a) (hp : (2^(a-2)*3^b-1).Prime) :
    ¬ ((a-2)%5=0 ∧ b%5=0) := by
  rintro ⟨h,k⟩
  let t : ℕ := 2^((a-2)/5)*3^(b/5)
  have hl : 65536 ≤ t := huge (by omega)
  have ht : t^5 = 2^(a-2)*3^b := by
    unfold t
    rw [mul_pow, ← pow_mul, ← pow_mul, show (a-2)/5*5 = a-2 by omega, show b/5*5 = b by omega]
  rw [← ht] at hp
  have hh : t < t^5 := by
    simpa using Nat.pow_lt_pow_right (show 1 < t by omega) (show 1 < 5 by decide)
  rcases hp.eq_one_or_self_of_dvd _ (Nat.sub_one_dvd_pow_sub_one t 5) with hm|hm <;> omega

/-- The modulus is 11 * 17 * 19 * 31 * 61. The order of 3 divides 720
modulo each factor. Using 720 also keeps both signs of each pair. -/
lemma progressions {a b : ℕ}
    (ha : a=151 ∨ a=187 ∨ a=199 ∨ a=223 ∨ a=247 ∨ a=271 ∨ a=283)
    (hb : b%12=7)
    (m4 : (2^(a-2)*3^b-1).Prime) (m2 : (2^(a-1)*3^b-1).Prime)
    (p2 : (2^(a-1)*3^b+1).Prime) (m3 : (2^a*3^(b-1)-1).Prime)
    (p3 : (2^a*3^(b-1)+1).Prime) (hc : (2^a*3^b+1).primeFactors.card = 2) :
    (a,b%360) ∈ [(151,211),(151,331),(199,91),(199,211),(223,67),(223,187),
      (271,91),(271,211),(283,187),(283,307)] := by
  have table :
      ([151,187,199,223,247,271,283].all fun u : ℕ =>
        (List.range 60).all fun j =>
          let v := j*12+7
          decide (¬ ((u-2)%5=0 ∧ v%5=0) → ¬ 11 ∣ 2^u*3^v+1 →
            Nat.gcd (2^(u-2)*3^v-1) 6718723 = 1 →
            Nat.gcd (2^(u-1)*3^v-1) 6718723 = 1 →
            Nat.gcd (2^(u-1)*3^v+1) 6718723 = 1 →
            Nat.gcd (2^u*3^(v-1)-1) 6718723 = 1 →
            Nat.gcd (2^u*3^(v-1)+1) 6718723 = 1 →
            (u,v%360) ∈ [(151,211),(151,331),(199,91),(199,211),(223,67),(223,187),
              (271,91),(271,211),(283,187),(283,307)])) = true := by
    decide +kernel
  have hl : 151 ≤ a := by omega
  have ha7 : a%12=7 := by omega
  have hm : a ∈ [151,187,199,223,247,271,283] := by simpa using ha
  let i := (b%720)/12
  let r := i*12+7
  have hi : i ∈ List.range 60 := List.mem_range.mpr (by unfold i; omega)
  have hr : b%720 = r := by unfold r i; omega
  have hr1 : (b-1)%720 = r-1 := by omega
  have hr2 : b%360 = r%360 := by omega
  have hp : 3^720 ≡ 1 [MOD 6718723] := by decide +kernel
  have he := period hp b
  have he' := period hp (b-1)
  rw [hr] at he
  rw [hr1] at he'
  have aux {x y : ℕ} (eq : x ≡ y [MOD 6718723]) (h : x.Prime) (hx : 6718723 < x) :
      Nat.gcd y 6718723 = 1 := by
    rw [← eq.gcd_eq]
    exact (h.coprime_iff_not_dvd.mpr (fun hd =>
      (Nat.not_le_of_lt hx) (Nat.le_of_dvd (by decide) hd))).gcd_eq_one
  have big {u v : ℕ} (hu : 149 ≤ u) : 2^140 < 2^u*3^v := by
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (show 140 < u by omega))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hl4 := big (v:=b) (u:=a-2) (by omega)
  have hl2 := big (v:=b) (u:=a-1) (by omega)
  have hl3 := big (v:=b-1) (u:=a) (by omega)
  rw [hr2]
  apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table a hm) i hi)
  · change ¬ ((a-2)%5=0 ∧ r%5=0)
    have := avoidFifth hl m4
    omega
  · have hh := ((he.mul_left (2^a)).add_right 1).dvd_iff (show 11 ∣ 6718723 by decide)
    exact fun hd => avoidEleven hl ha7 hb hc (hh.mpr hd)
  · exact aux (Nat.ModEq.sub_right (by omega) (Nat.succ_le_of_lt (by positivity)) (he.mul_left (2^(a-2)))) m4 (by omega)
  · exact aux (Nat.ModEq.sub_right (by omega) (Nat.succ_le_of_lt (by positivity)) (he.mul_left (2^(a-1)))) m2 (by omega)
  · exact aux ((he.mul_left (2^(a-1))).add_right 1) p2 (by omega)
  · exact aux (Nat.ModEq.sub_right (by omega) (Nat.succ_le_of_lt (by positivity)) (he'.mul_left (2^a))) m3 (by omega)
  · exact aux ((he'.mul_left (2^a)).add_right 1) p3 (by omega)

/- A common divisor certificate for 278 terms in each progression.
The integer M is a product of small factors found by trial division.
Its factorization need not be trusted. In each row a gcd is checked
to lie strictly between 1 and a lower bound for all five cofactors. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma lowerBound {a b : ℕ} (ha : 151 ≤ a)
    (hs : (a,b%360) ∈ [(151,211),(151,331),(199,91),(199,211),(223,67),(223,187),
      (271,91),(271,211),(283,187),(283,307)])
    (m4 : (2^(a-2)*3^b-1).Prime) (m2 : (2^(a-1)*3^b-1).Prime)
    (p2 : (2^(a-1)*3^b+1).Prime) (m3 : (2^a*3^(b-1)-1).Prime)
    (p3 : (2^a*3^(b-1)+1).Prime) : 100000 < b := by
  by_contra! h
  let M : ℕ := 53234031576701485073056481628554484844798020921505294322137702081823096694463226226627290179570658535076514922375683324133740226869425333997911794525567439237404811127518485078570773879365006962140924913326294863338629612851349814975105790523896964465913519127168407975101136159976460830185063712429538654628957879032541055073529948183526163894293438118593473303906476815749387568604243310104490754427979213837507230030891300011663421080496795109980257649328442113947564734409805895676709758556620347555179627853705888760552851611306851747403011257325371741989494074294410468217281717103989362520223980916265530297161670746226542891700512988478279913204669781506492062927968384413072089467193389139550624368149069227215263588714950243066123558627463985154906003056701799712619599623588923440076792078448423367332027220246744810712725721
  let bad := fun x : ℕ => decide (1 < x.gcd M ∧ x.gcd M < 2^140)
  have table :
      ([(151,211),(151,331),(199,91),(199,211),(223,67),(223,187),
        (271,91),(271,211),(283,187),(283,307)].all fun z : ℕ × ℕ =>
        (List.range 278).all fun i =>
          let u := z.1
          let v := z.2 + 360*i
          bad (2^(u-2)*3^v-1) || bad (2^(u-1)*3^v-1) || bad (2^(u-1)*3^v+1) ||
            bad (2^u*3^(v-1)-1) || bad (2^u*3^(v-1)+1)) = true := by
    unfold bad M
    decide +kernel
  have hi : b/360 ∈ List.range 278 := List.mem_range.mpr (by omega)
  have test := List.all_eq_true.mp (List.all_eq_true.mp table _ hs) _ hi
  dsimp only at test
  rw [Nat.mod_add_div] at test
  have good {x : ℕ} (hp : x.Prime) (hx : 2^140 ≤ x) : bad x = false := by
    unfold bad
    apply decide_eq_false
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left x M) with hh|hh <;> omega
  have big {u v : ℕ} (hu : 149 ≤ u) : 2^140 < 2^u*3^v := by
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (show 140 < u by omega))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hl4 := big (v:=b) (u:=a-2) (by omega)
  have hl2 := big (v:=b) (u:=a-1) (by omega)
  have hl3 := big (v:=b-1) (u:=a) (by omega)
  rw [good m4 (by omega), good m2 (by omega), good p2 (by omega), good m3 (by omega),
    good p3 (by omega)] at test
  contradiction

/-- The surviving progressions with b congruent to 31 modulo 60. -/
def H1 : Prop :=
  ∀ a b : ℕ, (a,b%360) ∈ [(151,211),(151,331),(199,91),(199,211),(271,91),(271,211)] →
    100000 < b →
    (2^(a-2)*3^b-1).Prime → (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    (2^a*3^b-5).primeFactors.card = 2 → (2^a*3^b-1).primeFactors.card = 2 →
    (2^a*3^b+1).primeFactors.card = 2 → False

/-- The surviving progressions with b congruent to 7 modulo 60. -/
def H2 : Prop :=
  ∀ a b : ℕ, (a,b%360) ∈ [(223,67),(223,187),(283,187),(283,307)] →
    100000 < b →
    (2^(a-2)*3^b-1).Prime → (2^(a-1)*3^b-1).Prime → (2^(a-1)*3^b+1).Prime →
    (2^a*3^(b-1)-1).Prime → (2^a*3^(b-1)+1).Prime →
    (2^a*3^b-5).primeFactors.card = 2 → (2^a*3^b-1).primeFactors.card = 2 →
    (2^a*3^b+1).primeFactors.card = 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ a b ha hb m4 m2 p2 m3 p3 c5 c1 d1
  have hs := progressions ha hb m4 m2 p2 m3 p3 d1
  have hl := lowerBound (by omega) hs m4 m2 p2 m3 p3
  have cases' : (a,b%360) ∈ [(151,211),(151,331),(199,91),(199,211),(271,91),(271,211)] ∨
      (a,b%360) ∈ [(223,67),(223,187),(283,187),(283,307)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    tauto
  rcases cases' with h|h
  · exact h₁ a b h hl m4 m2 p2 m3 p3 c5 c1 d1
  · exact h₂ a b h hl m4 m2 p2 m3 p3 c5 c1 d1

end OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H2_R1_H2_R1
