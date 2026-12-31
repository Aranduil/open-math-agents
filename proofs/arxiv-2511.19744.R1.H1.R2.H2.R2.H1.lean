import OMAReductions.R_arxiv_2511_19744_R1_H1_R2_H2_R2
import Mathlib

-- Credit: @retiredrats
-- Source: https://arxiv.org/abs/2511.19744
-- We use @famininoo's initial product and the criterion isTodaPrime_of
-- in the ancestor arxiv-2511.19744.R1. The list and all tests are checked here.

namespace TodaSieve
open OMA.S_arxiv_2511_19744

/-- At every step the new candidate is coprime to the running product.
    All divisibility tests p-1 | 4B use the initial B. -/
def valid (B M : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a = M)
  | a, p :: ps =>
      decide (10000 < p ∧ p < 100000000 ∧ Nat.gcd p (Nat.factorial 10000) = 1 ∧
        (p-1) ∣ 4*B ∧ a.Coprime p) && valid B M (a*p) ps

lemma prime (p : ℕ) (h : 10000 < p) (hu : p < 100000000)
    (hd : Nat.gcd p (Nat.factorial 10000) = 1) : p.Prime := by
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) bad
  have le : p.minFac ≤ 10000 := by
    by_contra hi
    have := Nat.pow_le_pow_left (show 10000 ≤ p.minFac by omega) 2
    omega
  have d := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) le)
  rw [hd] at d
  exact (Nat.minFac_prime (by omega : p ≠ 1)).not_dvd_one d

theorem member {B M a p : ℕ} {ps : List ℕ} (ok : valid B M a ps = true)
    (hp : p ∈ ps) : p.Prime ∧ 2 < p ∧ p < 100000000 ∧ (p-1) ∣ 4*B := by
  induction ps generalizing a with
  | nil => simp at hp
  | cons q qs ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨h,g,f,d,_⟩,rest⟩ := ok
    rcases List.mem_cons.mp hp with rfl|tail
    · exact ⟨prime _ h g f,by omega,g,d⟩
    · exact ih rest tail

theorem combine {B M a n : ℕ} {ps : List ℕ} (ok : valid B M a ps = true)
    (ha : a ∣ n) (all : ∀ p ∈ ps, p ∣ n) : M ∣ n := by
  induction ps generalizing a with
  | nil =>
    simp only [valid,decide_eq_true_eq] at ok
    rwa [← ok]
  | cons p ps ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,_,_,_,cop⟩,rest⟩ := ok
    exact ih rest (cop.mul_dvd_of_dvd_of_dvd ha (all p (by simp)))
      (fun q hq => all q (List.mem_cons_of_mem _ hq))

/-- Either two certified primes are absent, or at most one missing
    factor suffices to make n divisible by the entire product. -/
theorem obstruction {B M n : ℕ} {ps : List ℕ} (ok : valid B M B ps = true)
    (hb : B ∣ n) :
    (∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) ∨
      ∃ r : ℕ, 1 ≤ r ∧ r < 100000000 ∧ M ∣ n*r := by
  have good : ∀ p ∈ ps, ¬p ∣ n → IsTodaPrime n p := by
    intro p mem miss
    obtain ⟨ph,pl,_,d⟩ := member ok mem
    exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of ph
      (ph.odd_of_ne_two (by omega)) (d.trans (Nat.mul_dvd_mul_left 4 hb)) miss
  by_cases all : ∀ p ∈ ps, p ∣ n
  · exact Or.inr ⟨1,by decide,by decide,by simpa using combine ok hb all⟩
  push Not at all
  obtain ⟨p,mp,hp⟩ := all
  by_cases rest : ∀ q ∈ ps, q ≠ p → q ∣ n
  · obtain ⟨_,lo,hi,_⟩ := member ok mp
    right
    refine ⟨p,by omega,hi,combine ok (dvd_mul_of_dvd_left hb p) ?_⟩
    intro q mq
    by_cases h : q = p
    · rw [h];exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (rest q mq h) _
  push Not at rest
  obtain ⟨q,mq,ne,hq⟩ := rest
  exact Or.inl ⟨q,p,ne,good _ mq hq,good _ mp hp⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem close (n : ℕ) (h : 460829865830759097083225149738889141054512105053518936167095433130898126046827356188843033152404983062079453336551728362663070087884446348390692632058621382399840132502439568568931934445 ∣ n) :
    (∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) ∨
      ∃ r : ℕ, 1 ≤ r ∧ r < 100000000 ∧ 1189599153340201875767673052917638360784453565256399740284979347050146205563490313759622361802211438816667988743655079046798658048914747033547488171244753481486853333903262700684017349704810477521981316319712365341513059363800381703935737183849902740989687922108186425396469479266576971398543233624069499385158975992034323824019255791960003878048778372852649660403563720537966826739489289335285199833792512966949380391892781779893225319792760681648522829066338757855668825504538564208781076514149793713836696721539438053499757448618916110614460297716452363419123927219128627300542173871631412799465643987800386219799360636948482310242108736789317445705420479583398425230275438795441786493142645170062199663058483635215274531296350384493815495728053262522678813142261325503189101683240073729580304287411314608756261014331918978974530229297969915 ∣ n*r := by
  apply obstruction (ps := [
    951557, 952691, 972431, 1620887, 1622987, 1623029, 1733549,
    1783781, 1821167, 1867973, 1945331, 2068421, 2120621, 2190107,
    2228711, 2332661, 2378891, 3807053, 4338011, 4657061, 4756421,
    5125781, 5233559, 5472023, 6934757, 7614197, 7621541, 7964717,
    8383589, 8948519, 9101861, 9105911, 9344471, 9517631, 9532331,
    9538091, 9543623, 9810791, 10245533, 10251653, 10256621, 10263749,
    10469141, 11386211, 11667911, 12257411, 12806861, 16208861, 19035491,
    19074071, 19933829, 19935803, 20503397, 20533511, 20946557, 20971127,
    20983799, 21393461, 21422477, 22361567, 33559013, 35659493, 37363493,
    38898611, 39873767, 41887187, 41903237, 41909837, 41918831, 41928071,
    42795197, 44710349, 44731781, 48650171, 52396763, 68019629, 71642477,
    74657357, 76312997, 85576943, 85594709, 85611077, 87838019, 89485181,
    89508869, 89658047, 92264987, 93321581, 93519383, 94454147, 96412229,
    98409917]) _ h
  decide +kernel

end TodaSieve

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R2_H2_R2.H1 :=
  TodaSieve.close
