import OMAReductions.R_mo_474015_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

-- qtyan0721 with OpenAI Codex (GPT-6). Inspired by the variable generators
-- in Entin and ChatGPT 6.3 Astra, Hexagon 2612.04302v2, Sections 4-8.
-- We use the short directions i + cubeRoot(2) and a binary cubic on each quotient.
-- No assumption about prime distribution in the input shell is used by this reduction.
namespace OMA.R_mo_474015_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

-- For W_i the coefficient W is constant on each line in direction (i,1,0).
-- Its numerator A_i transfers the old inverse residue by the displayed identity.
theorem transferIdentity (i t u v : ℤ) :
    let W := (t-i*u)^3 + 6*i*(t-i*u)*v^2 + 2*(i^3-2)*v^3
    let A := i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
    W*(4*u*v^2-u^2*t-v*t^2)-A*(u^3-2*v^3) =
      (t^3+2*u^3+4*v^3-6*t*u*v) *
      (-3*i^2*u^2*v+3*i*t*u*v+i*u^3-2*i*v^3-t^2*v-t*u^2-2*u*v^2) := by
  dsimp only
  ring

theorem inverseTransfer {p n : ℕ} {F Q B W A y : ℤ}
    (hp : p.Prime) (hf : (p : ℤ) ∣ F) (hq : ¬(p : ℤ) ∣ Q)
    (hb : (p : ℤ) ∣ Q*n-B) (he : W*B-A*Q = F*y) :
    (p : ℤ) ∣ W*n-A := by
  have hd : (p : ℤ) ∣ Q*(W*n-A) := by
    rw [show Q*(W*n-A) = W*(Q*n-B)+F*y by linear_combination he]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hf _)
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hq

theorem normSize {t u v : ℤ} {P H : ℕ} (hH : H^3 ≤ 2*P)
    (ht : |t| ≤ (H : ℤ)) (hu : |u| ≤ (H : ℤ)) (hv : |v| ≤ (H : ℤ)) :
    |t^3+2*u^3+4*v^3-6*t*u*v| ≤ (26:ℤ)*P := by
  have h : (H : ℤ)^3 ≤ 2*P := by exact_mod_cast hH
  have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  have h2 := pow_le_pow_left₀ (abs_nonneg u) hu 3
  have h3 := pow_le_pow_left₀ (abs_nonneg v) hv 3
  have h4 := mul_le_mul (mul_le_mul ht hu (abs_nonneg _) (by positivity)) hv
    (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  have ha := abs_add_le (t^3+2*u^3) (4*v^3)
  have hb := abs_add_le (t^3) (2*u^3)
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℤ)<2),
    abs_of_pos (by norm_num : (0:ℤ)<4), abs_of_pos (by norm_num : (0:ℤ)<6)] at ha hb ⊢
  linarith only [h,h1,h2,h3,h4,ha,hb]

theorem uniqueLargePrime {P p q : ℕ} {F : ℤ} (hP : 26 ≤ P)
    (hp : p.Prime) (hp' : P < p) (hq : q.Prime) (hq' : P < q)
    (hf : F ≠ 0) (hs : |F| ≤ 26*(P:ℤ))
    (hd : (p:ℤ) ∣ F) (he : (q:ℤ) ∣ F) : p=q := by
  by_contra h
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr h
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hf)
    (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp he))
  rw [← Int.natCast_natAbs] at hs
  have hb : F.natAbs ≤ 26*P := by exact_mod_cast hs
  have hc : 26*P < p*q := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P (show 26 ≤ p by omega))
      (Nat.mul_lt_mul_of_pos_left hq' hp.pos)
  omega

-- Strictly fewer than p times the known divisor prevents a singular modulus.
theorem coprimeTag {P p d : ℕ} {W : ℤ}
    (hp : p.Prime) (hP : P < p) (hd : d < P)
    (h0 : W ≠ 0) (hw : (d:ℤ) ∣ W) (hsize : W.natAbs < P*d) :
    p.Coprime W.natAbs := by
  obtain ⟨k,hk⟩ := Int.natCast_dvd.mp hw
  rw [hk] at hsize ⊢
  have hpos : 0 < d*k := hk ▸ Int.natAbs_pos.mpr h0
  rw [Nat.mul_comm P] at hsize
  have hk' : k < P := Nat.lt_of_mul_lt_mul_left hsize
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) h
    omega
  · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos) h
    omega

theorem stripWitness {p n P X : ℕ} {W A : ℤ}
    (hP : P < p) (hn : n ≤ X) (hd : (p:ℤ) ∣ W*n-A) :
    ∃ b : ℤ, W ∣ (p:ℤ)*b+A ∧ (P:ℤ)*|b| ≤ |W| * X+|A| := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,⟨n,by linarith⟩,?_⟩
  have h1 := mul_le_mul_of_nonneg_right (show (P:ℤ) ≤ p by exact_mod_cast hP.le) (abs_nonneg b)
  have h2 := abs_sub (W*(n:ℤ)) A
  rw [hb,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),
    abs_of_nonneg (Int.natCast_nonneg n)] at h2
  exact h1.trans (h2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (n:ℤ) ≤ X) (abs_nonneg W)) le_rfl))

theorem smallMultiplier {p P : ℕ} {F : ℤ}
    (hP : P < p) (h0 : F ≠ 0) (hf : (p:ℤ) ∣ F) (hs : |F| ≤ 26*(P:ℤ)) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ 26 ∧ F = (p:ℤ)*m := by
  obtain ⟨m,hm⟩ := hf
  refine ⟨m, by intro h; simp [hm,h] at h0, ?_, hm⟩
  rw [hm,abs_mul,abs_of_nonneg (Int.natCast_nonneg p)] at hs
  have h : (P:ℤ) < p := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ (by omega : (0:ℤ) < p)
  linarith

theorem scaleExists (H : ℕ) (h : 1 ≤ H) :
    ∃ K : ℕ, 1 ≤ K ∧ K^160 ≤ H ∧ H < (K+1)^160 := by
  have large (m : ℕ) (hm : m ≠ 0) : H < (H+1)^m :=
    (Nat.lt_succ_self H).trans_le (Nat.le_self_pow hm (H+1))
  have hz : ∃ k : ℕ, H < (k+1)^160 := ⟨H,large 160 (by decide)⟩
  let K := Nat.find hz
  have hK : H < (K+1)^160 := Nat.find_spec hz
  have hk : K ≠ 0 := by
    intro he
    rw [he,Nat.zero_add,one_pow] at hK
    omega
  have hh := Nat.find_min hz (show K-1 < K by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
  exact ⟨K,by omega,le_of_not_gt hh,hK⟩


-- Count incidences without a factor equal to the number of directions.
theorem incidence {β : Type} [DecidableEq β] (T : Finset β) (I : Finset ℕ)
    (tag hit : ℕ → β → Prop) (R : Set ℕ) (f : ℕ → β)
    (hf : ∀ p ∈ R, f p ∈ T) (hinj : Set.InjOn f R)
    (hh : ∀ p ∈ R, ∀ i ∈ I, tag i (f p) → hit i (f p))
    {a b : ℝ} (hI : 0 < I.card)
    (ha : (((T.filter fun x => 100000000 * (I.filter fun i => tag i x).card < I.card).card : ℕ) : ℝ) ≤ a)
    (hb : ∀ i ∈ I, ((T.filter fun x => tag i x ∧ hit i x).card : ℝ) ≤ b) :
    (R.ncard : ℝ) ≤ a + 100000000 * b := by
  classical
  let L := T.filter fun x => 100000000 * (I.filter fun i => tag i x).card < I.card
  let G := T.filter fun x => I.card ≤ 100000000 * (I.filter fun i => tag i x).card ∧
    ∀ i ∈ I, tag i x → hit i x
  have hcard : R.ncard ≤ L.card + G.card := by
    have sub : ∀ p ∈ R, f p ∈ (↑(L ∪ G) : Set β) := by
      intro p hp
      apply mem_coe.mpr
      apply mem_union.mpr
      rcases lt_or_ge (100000000 * (I.filter fun i => tag i (f p)).card) I.card with h|h
      · exact Or.inl (mem_filter.mpr ⟨hf p hp,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hf p hp,h,hh p hp⟩)
    have h := Set.ncard_le_ncard_of_injOn f sub hinj (finite_toSet _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans (card_union_le _ _)
  have hc : (G.card : ℝ) * I.card ≤ (100000000:ℝ) * (I.card * b) := by
    calc
      _ = ∑ _x ∈ G, (I.card : ℝ) := by simp
      _ ≤ ∑ x ∈ G, (100000000:ℝ) * (∑ i ∈ I, if tag i x then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [sum_boole]
        exact_mod_cast (mem_filter.mp hx).2.1
      _ = 100000000 * ∑ i ∈ I, ∑ x ∈ G, if tag i x then (1:ℝ) else 0 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
      _ ≤ 100000000 * ∑ _i ∈ I, b := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro i hi
        rw [sum_boole]
        refine le_trans ?_ (hb i hi)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hg,ht⟩ := mem_filter.mp hx
        obtain ⟨hx',-,hu⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨hx',ht,hu i hi ht⟩
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : (G.card : ℝ) ≤ 100000000 * b := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hI : (0:ℝ) < I.card)
    linarith only [hc]
  exact (show (R.ncard : ℝ) ≤ (L.card : ℝ) + G.card by exact_mod_cast hcard).trans
    (add_le_add ha hg)


-- A purely geometric exception estimate in the whole box. The prime factors
-- r,s describe two linear congruences, not a prime value of the norm.
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ P H K : ℕ, N ≤ P → H^3 ≤ 2*P →
  2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 →
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  ((T.filter fun x => 100000000 * (I.filter fun j => tag j x).card < I.card).card : ℝ)
    ≤ C * (P : ℝ)^(1-(1/500:ℝ))

-- One direction at a time. Only small divisors of g are excluded.
-- There is no primality test on g, no unknown root, and no average over j.
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ P H K X : ℕ, N ≤ P → H^3 ≤ 2*P →
  2*P < (H+1)^3 → 1 ≤ K → K^160 ≤ H → H < (K+1)^160 → 1 ≤ X → X ≤ P →
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  let F := fun (x : ℤ × ℤ × ℤ) =>
    x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2
  let A := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let t := x.1
    let u := x.2.1
    let v := x.2.2
    i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
  let hit := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ (g : ℕ) (m b : ℤ), P < g ∧ g ≤ 2*P ∧
      (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
      m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W j x).natAbs ∧
      W j x ∣ (g:ℤ)*b+A j x ∧ (P:ℤ)*|b| ≤ |W j x| * X + |A j x|
  ∀ j ∈ I, ((T.filter fun x => tag j x ∧ hit j x).card : ℝ)
    ≤ C * ((X:ℝ)/Real.log P + (P : ℝ)^(1-(1/500:ℝ)))


set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_mo_474015_R1_H2_R1.H2 := by
  rintro ⟨C,hC,N,hN⟩ ⟨D,hD,L,hL⟩
  refine ⟨C+100000000*D, 1/500, by linarith, by norm_num, max 26 (max N L), ?_⟩
  intro P H₀ X hP hH₀ hx hX
  have hp26 : 26 ≤ P := by omega
  obtain ⟨H,hH,hbox⟩ := OMA.R_mo_474015_R1_H2_R1.boxSize P
  have hpos : 1 ≤ H := by
    by_contra! h
    rw [show H = 0 by omega] at hbox
    norm_num at hbox
    omega
  have hle : (H₀ : ℤ) ≤ H := by
    have h : H₀ ≤ H := by
      by_contra! hh
      have := pow_le_pow_left₀ (Nat.zero_le (H+1)) (show H+1 ≤ H₀ by omega) 3
      omega
    exact_mod_cast h
  obtain ⟨K,hk,hK,hK'⟩ := scaleExists H hpos
  let B := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let T := B ×ˢ B ×ˢ B
  let I := Finset.Ioc K (2*K)
  let W := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let w := x.1-i*x.2.1
    w^3 + 6*i*w*x.2.2^2 + 2*(i^3-2)*x.2.2^3
  let tag := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ r s : ℕ, r.Prime ∧ r % 3 = 2 ∧ s.Prime ∧ s % 3 = 2 ∧
      H^72 < r^100 ∧ r^100 ≤ H^73 ∧ H^73 < s^100 ∧ s^100 ≤ H^74 ∧
      r*s < P ∧ W j x ≠ 0 ∧ ((r*s : ℕ):ℤ) ∣ W j x ∧ (W j x).natAbs < P*(r*s)
  let F := fun (x : ℤ × ℤ × ℤ) =>
    x.1^3+2*x.2.1^3+4*x.2.2^3-6*x.1*x.2.1*x.2.2
  let A := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    let i : ℤ := j
    let t := x.1
    let u := x.2.1
    let v := x.2.2
    i^3*(t^2*v+t*u^2-4*u*v^2) + i^2*(-3*t^2*u+6*u^2*v) +
      i*(2*t^3-2*u^3-4*v^3) - 4*t^2*v+2*t*u^2+4*u*v^2
  let hit := fun (j : ℕ) (x : ℤ × ℤ × ℤ) =>
    ∃ (g : ℕ) (m b : ℤ), P < g ∧ g ≤ 2*P ∧
      (∀ d : ℕ, 2 ≤ d → d^200 ≤ P → ¬ d ∣ g) ∧
      m ≠ 0 ∧ |m| ≤ 26 ∧ F x = (g:ℤ)*m ∧ g.Coprime (W j x).natAbs ∧
      W j x ∣ (g:ℤ)*b+A j x ∧ (P:ℤ)*|b| ≤ |W j x| * X + |A j x|
  let R : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H₀ : ℤ) ∧ |u| ≤ (H₀ : ℤ) ∧ |v| ≤ (H₀ : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)}
  have pick : ∀ p ∈ R, ∃ x : ℤ × ℤ × ℤ, x ∈ T ∧
      F x ≠ 0 ∧ |F x| ≤ 26*(P:ℤ) ∧ (p:ℤ) ∣ F x ∧
      ∀ j ∈ I, tag j x → hit j x := by
    rintro p ⟨hp, hp2, hpr, -, t,u,v, ht,hu,hv,h0,hf,hq,n,-,hn,hb⟩
    have hs := normSize hH₀ ht hu hv
    have hB : (t,u,v) ∈ T := by
      exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (ht.trans hle)),
        mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (hu.trans hle)),
          mem_Icc.mpr (abs_le.mp (hv.trans hle))⟩⟩
    refine ⟨(t,u,v),hB,h0,hs,hf,?_⟩
    rintro j _ ⟨r,s,-,-,-,-,-,-,-,-,hrs,hw,hd,hsz⟩
    have hinv : (p:ℤ) ∣ W j (t,u,v)*n-A j (t,u,v) :=
      inverseTransfer hpr hf hq hb (transferIdentity (j:ℤ) t u v)
    obtain ⟨b, hdiv,hbnd⟩ := stripWitness hp hn hinv
    obtain ⟨m,hm0,hm,he⟩ := smallMultiplier hp h0 hf hs
    refine ⟨p,m,b,hp,hp2,?_,hm0,hm,he,coprimeTag hpr hp hrs hw hd hsz,hdiv,hbnd⟩
    intro d h2 h200 hdp
    have hdP := (Nat.le_self_pow (show (200:ℕ) ≠ 0 by decide) d).trans h200
    rcases hpr.eq_one_or_self_of_dvd d hdp with he'|he' <;> omega
  choose! f h using pick
  have inj : Set.InjOn f R := by
    intro p hp q hq he
    have hh := (h q hq).2.2.2.1
    rw [← he] at hh
    exact uniqueLargePrime hp26 hp.2.2.1 hp.1 hq.2.2.1 hq.1 (h p hp).2.1
      (h p hp).2.2.1 (h p hp).2.2.2.1 hh
  have hi : 0 < I.card := by
    unfold I
    rw [Nat.card_Ioc]
    omega
  have hbound := incidence T I tag hit R f (fun p hp => (h p hp).1) inj
    (fun p hp => (h p hp).2.2.2.2) hi
    (hN P H K (by omega) hH hbox hk hK hK')
    (hL P H K X (by omega) hH hbox hk hK hK' hx hX)
  have hn : (0:ℝ) ≤ (X:ℝ)/Real.log P :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  refine hbound.trans ?_
  linarith only [mul_nonneg (show 0 ≤ C by linarith) hn]

end OMA.R_mo_474015_R1_H2_R1_H2_R1
