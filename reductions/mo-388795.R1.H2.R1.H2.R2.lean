import OMAReductions.R_mo_388795_R1_H2_R1
-- Credit: @kumagi
/-!
# MO 388795. Minimal patterns and finite sieves

Source: https://mathoverflow.net/questions/388795. Statement by @jarrettbranch.
The two patterns and twelve phases at width 50 are from the project notes
of @alinamuliak and @sunidhiashtekar. The latter also gave a two-sample
certificate for one special family. Here the two-sample argument applies
to every minimal obstruction. It preserves hits and misses exactly in
finite sieves. No distribution result for primes is assumed.

The two remaining statements are open. The converse uses the parent
reduction by @uos1231234, with its wheel hypothesis checked below.
-/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R2
open OMA.S_mo_388795
open OMA.R_mo_388795_R1 (prefix_add)

/-- The two reflected 15-tuples, restricted to twelve phases. -/
def H1 : Prop :=
  ∀ a : ℕ, 51 ≤ a → ∀ j : ℕ,
    ((j = 1 ∧ a % 445740 ∈ ({26886,40146,201306,214566,298206,388986} : Finset ℕ)) ∨
     (j = 48 ∧ a % 445740 ∈ ({56706,147486,231126,244386,405546,418806} : Finset ℕ))) →
    ∃ i ∈ ({0,j,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ),
      ¬ (((a+i)^2-(a+i)+4)/2).Prime

/-- Longer minimal obstructions. Every proper subinterval obeys its
capacity, and every sufficiently inclusive finite sieve realizes exactly
this pattern on an infinite arithmetic progression. -/
def H2 : Prop :=
  ∀ u : ℕ, 65 ≤ u → C 1 u = C 1 (u-1) →
    (∀ d : ℕ, 1 ≤ d → d < u → C 1 u < C 1 d + C 1 (u-d)) →
    ∀ J : Finset ℕ, J ⊆ Finset.Icc 1 u → 1 ∈ J → u ∈ J → J.card = C 1 u + 1 →
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ u → b-a+1 < u →
      (J ∩ Finset.Icc a b).card ≤ C 1 (b-a+1)) →
    (∃ B : ℕ, 0 < B ∧ ∀ M : ℕ, 0 < M → B ∣ M → ∃ r : ℕ, ∀ t : ℕ,
      ∀ i ∈ Finset.Icc 1 u, i ∈ J ↔
      Nat.Coprime (((r+2*M*t+i)^2-(r+2*M*t+i)+4)/2) M) →
    ∀ v : ℕ, u ≤ v → ∃ i ∈ J, ¬ (((v+i)^2-(v+i)+4)/2).Prime

lemma twice (x : ℕ) :
    2*((x^2-x+4)/2) = x^2-x+4 := by
  have hs := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have h : x^2 % 2 = x % 2 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h]
  omega

lemma congr_twice {x y d : ℕ} (h : x ≡ y [MOD d]) :
    2*((x^2-x+4)/2) ≡ 2*((y^2-y+4)/2) [MOD d] := by
  rw [twice,twice]
  exact ((h.pow 2).sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)
    (Nat.le_self_pow (by decide : 2 ≠ 0) y) h).add_right 4

lemma congr_half {x y d : ℕ} (h : x ≡ y [MOD 2*d]) :
    (x^2-x+4)/2 ≡ (y^2-y+4)/2 [MOD d] :=
  Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (congr_twice h)

lemma coprime_prime {x y p : ℕ} (hp : p.Prime) (hy : ¬ p ∣ (y^2-y+4)/2)
    (h : x ≡ y [MOD p^2]) : ¬ p ∣ (x^2-x+4)/2 := by
  have e : (x^2-x+4)/2 ≡ (y^2-y+4)/2 [MOD p] := by
    by_cases he : p = 2
    · subst p
      exact congr_half h
    have cp : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr he
    exact Nat.ModEq.cancel_left_of_coprime cp
      (congr_twice (h.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))))
  exact fun hd => hy (Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

/-- Preserve the *entire* hit pattern, including all misses, on an
arithmetic progression for every sieve containing the primes up to 2v.
At a prime up to f(v) keep the shift v. Above f(v) the shift 0 avoids
all divisibilities. A composite in the original block has a factor at
most 2v, so it cannot become a survivor. Squared CRT moduli handle 2. -/
theorem lift_pattern (u v : ℕ) (hu : u ≤ v) (hv : 50 ≤ v) (J : Finset ℕ)
    (hits : ∀ i ∈ Finset.Icc 1 u, i ∈ J ↔ (((v+i)^2-(v+i)+4)/2).Prime)
    (M : ℕ) (hM : 0 < M) (mult : (2*v).factorial ∣ M) :
    ∃ r : ℕ, ∀ t : ℕ, ∀ i ∈ Finset.Icc 1 u, i ∈ J ↔
      Nat.Coprime (((r+2*M*t+i)^2-(r+2*M*t+i)+4)/2) M := by
  let b := fun p => if p ≤ (v^2-v+4)/2 then v else 0
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset b (fun p => p^2) M.primeFactors
    (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq => (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow_left 2).pow_right 2)
  refine ⟨r,?_⟩
  intro t i hi
  obtain ⟨il,iu⟩ := Finset.mem_Icc.mp hi
  rw [hits i hi]
  have congr (p : ℕ) (hpm : p ∣ M) : r+2*M*t+i ≡ r+i [MOD 2*p] :=
    (Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 hpm) t))).add_right i
  constructor
  · intro prime
    by_contra bad
    obtain ⟨p,hp,hd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hpr := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hM.ne'⟩)
    have dv := Nat.modEq_zero_iff_dvd.mp
      ((congr_half (congr p hpm)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    refine coprime_prime hp ?_ (Nat.ModEq.add_right i hpr) dv
    unfold b
    split
    next h =>
      intro he
      have eq := (Nat.prime_dvd_prime_iff_eq hp prime).mp he
      have := twice (v+i)
      have := twice v
      have := Nat.le_self_pow (by decide : 2 ≠ 0) v
      have lt : v^2+v+i < (v+i)^2+v := by nlinarith
      omega
    next h =>
      rw [zero_add]
      intro he
      have := Nat.le_of_dvd (by omega : 0 < (i^2-i+4)/2) he
      have isq : i ≤ i^2 := Nat.le_self_pow (by decide : 2 ≠ 0) i
      have lt : i^2+v ≤ v^2+i := by nlinarith [Nat.mul_le_mul_right (i+v) (iu.trans hu)]
      omega
  · intro cp
    by_contra np
    let n := ((v+i)^2-(v+i)+4)/2
    have hn : 2 ≤ n := by unfold n;omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) np
    have low : p ≤ 2*v := by
      have l := Nat.pow_le_pow_left (by omega : v+i ≤ 2*v) 2
      have hl : 4 ≤ (2*v)^2 := by nlinarith
      have h : n ≤ (2*v)^2 := by unfold n; omega
      nlinarith
    have hpm := (Nat.dvd_factorial hp.pos low).trans mult
    have hpr := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hM.ne'⟩)
    have le : p ≤ (v^2-v+4)/2 := by
      have : 4*v+v ≤ v^2 := by nlinarith
      omega
    rw [show b p = v from if_pos le] at hpr
    have nd : ¬ p ∣ ((r+i)^2-(r+i)+4)/2 := by
      intro hd
      have dv := Nat.modEq_zero_iff_dvd.mp
        ((congr_half (congr p hpm)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dv,hpm⟩) cp
    exact coprime_prime hp nd (Nat.ModEq.add_right i hpr.symm) (Nat.minFac_dvd n)

lemma sieve {n r M : ℕ} (hn : 50 ≤ n) (hm : 0 < M) (hb : M ≤ 510)
    (hp : ((n^2-n+4)/2).Prime) (he : n ≡ r [MOD 2*M]) :
    Nat.Coprime ((r^2-r+4)/2) M := by
  have gt : 510 < (n^2-n+4)/2 := by
    have : n+1022 ≤ n^2 := by nlinarith
    omega
  rw [Nat.coprime_iff_gcd_eq_one,← (congr_half he).gcd_eq]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hm hd).not_gt (by omega))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/574370d7368ab4fe13a16b5068424c6ce6aa1367/reductions/mo-388795.R3.lean
-- Credit: @ordinarybob (countMono).
private lemma countMono (start : ℕ) {left right : ℕ} (bound : left ≤ right) : C start left ≤ C start right := by
  apply Finset.card_le_card
  intro index member
  obtain ⟨inside, prime⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp inside).1, (Finset.mem_Icc.mp inside).2.trans bound⟩, prime⟩


/- Compare windows against one common prefix table for the sieve by
2,3,5,17. Entries are nine bits wide, starting with index 0. Both
recurrences and the finite differences are checked by the kernel. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem wheel :
    (∀ v w : ℕ, 49 ≤ v → 1 ≤ w →
      (w ≤ 49 ∨ (51 ≤ w ∧ w ≤ 64) ∨ w=67 ∨ (70 ≤ w ∧ w ≤ 72) ∨
        w=75 ∨ w=79 ∨ w=82 ∨ w=83) → C (v+1) (v+w) ≤ C 1 w) ∧
    (∀ a : ℕ, 51 ≤ a → 14 < C a (a+50-1) →
      a%1020=306 ∨ a%1020=366 ∨ a%1020=606 ∨ a%1020=666) := by
  let T := fun i : ℕ => ((0x8240e07038140a050280c06030180c0201007fbf9fcfe7f3f9fcfe7f3f9fcfe7ebf1f8fc7dbedf6fb7dbedf6fb7dbe9f4fa7cbe5f2f97cbe1f0f87bbd9ecf67abd5eaf57abd1e8f479bcde6f3793c9e4f2793c5e2f1783c1e0f0783c1e0f0783c1e0f0783bddeef773b9dcee773b5daed76bb1d8ec75badd6eb75ba9d4ea74ba1d0e873b9dcee773b99cce672b95cae572b95cae572b91c8e471b89c4e271389c4e271389c4e270b81c0e06fb7dbedf6fb79bcde6f375badd6e371b8dc6e36db6db6d369b4da6cb65b2d96cb61b0d86bb5daed76b359acd66b355aad56ab51a8d46a351a8d46a351a8d469b49a4d268b45a2d168b41a0d06833d9ecf67b3d9ecf67b399cce66b3198cc65b2d96cb65b2d96cb6532994ca64b2592c964b2190c863b198cc6633198cc6633198cc662b1188c461b0d86c361b0984c26130984c260b0582c160b0180c0602fd7ebf5f2f97cbe5f2f57abd5e2f178bc5daed76bb5dae974ba5cae170b85c2e170b85c2e170b85bad96cb65b2d96cb65b2d56ab55aad168b459acd66b359acd66b3592c562b1582c160b0582bd5eaf572b95cae56ab55aad56ab158ac55aad56ab55aad56ab55aad56ab552a552a9542a150a85429d4ea753a994ca652a954aa552a9148a451a8944a250a8542a150a8140a04fa7d3e9f4fa7d3e9f4fa793c9e4ea71389c4e271389c4e271389c4da69349a4ca6532994ca6130984c25d2e974b2592c964b2552a954a24d269349249249249245229148241209047a3d1e8f47a391c8e472351a8d46a351a8d46a351a8d4622d168b45229148a45225128944a21108843a1d0e8743a190c8642a1108844221108844220d068341209048240a05028140a050281401fcfe7f3f9fcfe7f3f9fcfe7f3f1f4fa7d3e1f0f87c3e1ecf67b3d9ecf67b3d1e8f47a3d1e4f2793c1dcee773b1d8ec763b1d4ea753a9d4ea753a1d0e8743a1cce673391c4e271389c4e271389c4e271381bcde6f379bcde6f379b8dc6e371b4da6d361b0d86c361b0d86c359a8d46a349a4d269349a0d0683399cce6733198cc6633194ca653218cc6633198cc6633198cc66331188c46230984c26130980c0603017cbe5f2f178bc5e2f174ba5d2e16cb65b2d168b45a2d164b2592c160b0582b95cae572b958ac562a950a8542a150a8542a150a85429948a45228944a25128944a25128940a0502793c9e4f279389c4e26930984c2592c964b25928944a2492492492412090482411c8e47231148a45229148a45229148a452291088442190c8643219088442211048241201008040200fc7e3f1f0f47a3d1e8f47a3d1e8f0783c1d8ec763b1d0e8743a1d0e8743a1c8e070381c0e070381c0e070381b8d86c361a8d46a351a8d068341a0cc6633190c86432190c46231180c06030178bc5e2f178b85c2e170b85c2e168b45a2d168b0582c158a8542a150a8542a150a8542a148a050281389c4e27138984c26130944a25128944a251289048241188844221088442211088442211008040200f87c3e1f0f8783c1e0e870381c0e070381c0e070381c0d86c361b0d068341a0d06432190c86030180b85c2e170b8582c160b0542a150a05028140a04c2613090482412088442211088402010078381c0e070381c0e070381c0e06830180c0582c160b0582c160b05828140a048241209048201008038180c06028140a050281008040180c0603010080402010040201000000000000000000 : ℕ) >>> (9*i)) % 512
  let B := fun i : ℕ => ((0xb0582a150a85028140a04c26130984c2412090442211088442211088442211088401e0f078381c0e070381c0e070381a0d06830180c06030160b05828140a0502412090482410080401c0e07038180c06030180a05028100603018080200 : ℕ) >>> (9*i)) % 512
  have rt : ∀ i : Fin 1103, T (i.val+1) = T i.val +
      if Nat.Coprime ((i.val^2-i.val+4)/2) 510 then 1 else 0 := by
    unfold T
    decide +kernel
  have rb : ∀ i : Fin 83, B (i.val+1) = B i.val +
      if (((i.val+1)^2-(i.val+1)+4)/2).Prime then 1 else 0 := by
    unfold B
    decide +kernel
  have sing (a : ℕ) : C a a = if ((a^2-a+4)/2).Prime then 1 else 0 := by
    rw [C,Finset.Icc_self,Finset.filter_singleton]
    split <;> simp
  have pref (i : ℕ) (hi : i ≤ 83) : C 1 i = B i := by
    induction i with
    | zero => unfold B; decide +kernel
    | succ i ih =>
      have e := rb ⟨i,hi⟩
      dsimp only at e
      rw [prefix_add,sing,e,ih (by omega)]
  have bound (v : ℕ) (hv : 49 ≤ v) (w : ℕ) (hw : w ≤ 83) :
      C 1 (v+w) + T ((v+1)%1020) ≤ C 1 v + T ((v+1)%1020+w) := by
    induction w with
    | zero => simp
    | succ w ih =>
      specialize ih (by omega)
      let r := (v+1)%1020+w
      have e := rt ⟨r,by unfold r;omega⟩
      dsimp only at e
      rw [← Nat.add_assoc,← Nat.add_assoc,prefix_add (v+w) 1,sing]
      unfold r at e
      rw [e]
      have h : v+w+1 ≡ (v+1)%1020+w [MOD 2*510] := by
        rw [show v+w+1=v+1+w by omega]
        exact (Nat.mod_modEq _ _).symm.add_right _
      split
      next yes => rw [if_pos (sieve (by omega) (by decide) le_rfl yes h)]; omega
      next => split <;> omega
  have fast : ∀ r : Fin 1020, ∀ w : Fin 84,
      w.val ≤ 49 ∨ (51 ≤ w.val ∧ w.val ≤ 64) ∨ w.val=67 ∨
      (70 ≤ w.val ∧ w.val ≤ 72) ∨ w.val=75 ∨ w.val=79 ∨ w.val=82 ∨ w.val=83 →
      T (r.val+w.val) ≤ T r.val + B w.val := by
    have chunks : ∀ b : Fin 17, ∀ z : Fin 60, ∀ w : Fin 84,
        w.val ≤ 49 ∨ (51 ≤ w.val ∧ w.val ≤ 64) ∨ w.val=67 ∨
        (70 ≤ w.val ∧ w.val ≤ 72) ∨ w.val=75 ∨ w.val=79 ∨ w.val=82 ∨ w.val=83 →
        T (60*b.val+z.val+w.val) ≤ T (60*b.val+z.val) + B w.val := by
      unfold T B
      intro b
      fin_cases b <;> decide +kernel
    intro r w hw
    have h := chunks ⟨r.val/60,by omega⟩ ⟨r.val%60,by omega⟩ w hw
    dsimp only at h
    rwa [Nat.div_add_mod] at h
  have phases : ∀ r : Fin 1020, T r.val + 14 < T (r.val+50) →
      r.val=306 ∨ r.val=366 ∨ r.val=606 ∨ r.val=666 := by
    unfold T
    decide +kernel
  constructor
  · intro v w hv _ range
    have h := bound v hv w (by omega)
    rw [prefix_add v w] at h
    have g := fast ⟨(v+1)%1020,by omega⟩ ⟨w,by omega⟩ range
    dsimp only at g
    rw [pref w (by omega)]
    omega
  · intro a ha bad
    have h := bound (a-1) (by omega) 50 (by decide)
    rw [prefix_add (a-1) 50,show a-1+1=a by omega,show a-1+50=a+50-1 by omega] at h
    apply phases ⟨a%1020,by omega⟩
    dsimp only
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma fifty (one : H1) (a : ℕ) (ha : 51 ≤ a) : C a (a+50-1) ≤ C 1 50 := by
  by_contra! bad
  rw [show C 1 50 = 14 by decide +kernel] at bad
  have phase := wheel.2 a ha bad
  have extract (r : ℕ) (S : Finset ℕ) (e : a%1020 = r)
      (hc : S.card = 15)
      (cert : ∀ i : Fin 50, Nat.Coprime (((r+i.val)^2-(r+i.val)+4)/2) 510 → i.val ∈ S) :
      ∀ i ∈ S, (((a+i)^2-(a+i)+4)/2).Prime := by
    let A := (Finset.Icc a (a+50-1)).filter fun n => ((n^2-n+4)/2).Prime
    let off := fun n => n-a
    have sub : A.image off ⊆ S := by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hb
      apply cert ⟨n-a,by omega⟩
      apply sieve (by omega : 50 ≤ n) (by decide) (by decide) hp
      change n ≡ r+(n-a) [MOD 1020]
      have h : a ≡ r [MOD 1020] := by rw [← e];exact (Nat.mod_modEq _ _).symm
      simpa only [Nat.add_sub_of_le hl] using h.add_right (n-a)
    have hj : Set.InjOn off A := by
      intro x hx y hy he
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      unfold off at he
      omega
    have eq : A.image off = S := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_image_of_injOn hj,hc]
      exact bad
    intro i hi
    rw [← eq] at hi
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hn
    rwa [show a+off n=n from Nat.add_sub_of_le (Finset.mem_Icc.mp hb).1]
  let t := a%445740/1020
  have ht : t < 437 := by unfold t;omega
  have later (S : Finset ℕ) (h : ∀ i ∈ S, (((a+i)^2-(a+i)+4)/2).Prime) :
      ∀ i ∈ S, Nat.Coprime ((((a%445740)+i)^2-((a%445740)+i)+4)/2) 437 :=
    fun i hi => sieve (by omega : 50 ≤ a+i) (by decide) (by decide) (h i hi)
      (((Nat.mod_modEq a 445740).symm.of_dvd (by decide : 2*437 ∣ 445740)).add_right i)
  rcases phase with h|h|h|h
  · have hits := extract 306 ({0,1,4,9,13,16,21,24,25,28,33,36,45,48,49} : Finset ℕ) h (by decide +kernel) (by decide +kernel)
    have table : ∀ k : Fin 19, ∃ i ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,45,48,49} : Finset ℕ),
        ¬ Nat.Coprime (((k.val+i)^2-(k.val+i)+4)/2) 19 := by decide +kernel
    obtain ⟨i,hi,hn⟩ := table ⟨a%19,by omega⟩
    apply hn
    have e := ((Nat.mod_modEq a 19).symm.add_right i)
    have g := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19 2 = 1) (congr_twice e)
    change Nat.Coprime ((((a%19)+i)^2-((a%19)+i)+4)/2) 19
    rw [Nat.coprime_iff_gcd_eq_one,← g.gcd_eq]
    exact (hits i hi).coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 19) hd
      have : a+i+40 ≤ (a+i)^2 := by nlinarith
      omega)
  · have hits := extract 366 ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ) h (by decide +kernel) (by decide +kernel)
    have table : ∀ k : Fin 437,
                              let b := 366+1020*k.val
                              (∀ i ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ), Nat.Coprime (((b+i)^2-(b+i)+4)/2) 437) →
                              b ∈ ({26886,40146,201306,214566,298206,388986} : Finset ℕ) := by
      decide +kernel
    have he : a%445740 = 366+1020*t := by unfold t; omega
    have res := table ⟨t,ht⟩
    dsimp only at res
    rw [← he] at res
    obtain ⟨i,hi,hn⟩ := one a ha 1 (Or.inl ⟨rfl,res (later _ hits)⟩)
    exact hn (hits i hi)
  · have hits := extract 606 ({0,48,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ) h (by decide +kernel) (by decide +kernel)
    have table : ∀ k : Fin 437,
                              let b := 606+1020*k.val
                              (∀ i ∈ ({0,48,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ), Nat.Coprime (((b+i)^2-(b+i)+4)/2) 437) →
                              b ∈ ({56706,147486,231126,244386,405546,418806} : Finset ℕ) := by
      decide +kernel
    have he : a%445740 = 606+1020*t := by unfold t; omega
    have res := table ⟨t,ht⟩
    dsimp only at res
    rw [← he] at res
    obtain ⟨i,hi,hn⟩ := one a ha 48 (Or.inr ⟨rfl,res (later _ hits)⟩)
    exact hn (hits i hi)
  · have hits := extract 666 ({0,1,4,13,16,21,24,25,28,33,36,40,45,48,49} : Finset ℕ) h (by decide +kernel) (by decide +kernel)
    have table : ∀ k : Fin 19, ∃ i ∈ ({0,1,4,13,16,21,24,25,28,33,36,40,45,48,49} : Finset ℕ),
        ¬ Nat.Coprime (((k.val+i)^2-(k.val+i)+4)/2) 19 := by decide +kernel
    obtain ⟨i,hi,hn⟩ := table ⟨a%19,by omega⟩
    apply hn
    have e := ((Nat.mod_modEq a 19).symm.add_right i)
    have g := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 19 2 = 1) (congr_twice e)
    change Nat.Coprime ((((a%19)+i)^2-((a%19)+i)+4)/2) 19
    rw [Nat.coprime_iff_gcd_eq_one,← g.gcd_eq]
    exact (hits i hi).coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 19) hd
      have : a+i+40 ≤ (a+i)^2 := by nlinarith
      omega)

lemma translate (v a b : ℕ) :
    ((Finset.Icc a b).filter fun i => (((v+i)^2-(v+i)+4)/2).Prime).card =
      C (v+a) (v+b) := by
  unfold C
  apply Finset.card_bij (fun i _ => v+i)
  · intro i hi
    obtain ⟨h,p⟩ := Finset.mem_filter.mp hi
    have := Finset.mem_Icc.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),p⟩
  · intro i _ j _ e
    exact Nat.add_left_cancel e
  · intro j hj
    obtain ⟨h,p⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Icc.mp h
    have e : v+(j-v) = j := by omega
    exact ⟨j-v,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),by rwa [e]⟩,e⟩

/-- Work by shortest width, with no bound on the translate. A first
failure has one excess point. Both endpoints are forced, and even
splitting the prefix at an arbitrary interior point costs strictly more. -/
theorem windows (one : H1) (two : H2) (u : ℕ) :
    ∀ v : ℕ, 50 ≤ v → 1 ≤ u → u ≤ v → C (v+1) (v+u) ≤ C 1 u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v v50 hu hv
    by_contra! bad
    have long : 65 ≤ u := by
      by_contra! small
      by_cases h : u = 50
      · subst u
        rw [show v+50 = v+1+50-1 by omega] at bad
        exact bad.not_ge (fifty one _ (by omega))
      exact bad.not_ge (wheel.1 v u (by omega) hu (by omega))
    let J := (Finset.Icc 1 u).filter fun i => (((v+i)^2-(v+i)+4)/2).Prime
    have sub : J ⊆ Finset.Icc 1 u := Finset.filter_subset ..
    have hits (i) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2
    have exc : C 1 u < J.card := by unfold J; rwa [translate]
    have cap (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ u) (lt : b-a+1 < u) :
        (J ∩ Finset.Icc a b).card ≤ C 1 (b-a+1) := by
      have h := ih (b-a+1) lt (v+a-1) (by omega) (by omega) (by omega)
      rw [show v+a-1+1=v+a by omega,show v+a-1+(b-a+1)=v+b by omega] at h
      rw [← translate] at h
      refine le_trans (Finset.card_le_card ?_) h
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨h₂,hits i h₁⟩
    have splitCost (d : ℕ) (hd : 1 ≤ d) (lt : d < u) : C 1 u < C 1 d + C 1 (u-d) := by
      have eq : J ∩ Finset.Icc 1 d ∪ J ∩ Finset.Icc (d+1) u = J := by
        ext i
        simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_Icc]
        have h : i ∈ J → 1 ≤ i ∧ i ≤ u := fun hi => Finset.mem_Icc.mp (sub hi)
        by_cases hi : i ∈ J
        · have := h hi
          simp only [hi,true_and,iff_true]; omega
        · simp [hi]
      have l := cap 1 d le_rfl hd lt.le (by omega)
      have r := cap (d+1) u (by omega) lt le_rfl (by omega)
      rw [show d-1+1=d by omega] at l
      rw [show u-(d+1)+1=u-d by omega] at r
      apply exc.trans_le
      conv_lhs => rw [← eq]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add l r)
    have first : 1 ∈ J := by
      by_contra no
      have h := cap 2 u (by omega) (by omega) le_rfl (by omega)
      have eq : J ∩ Finset.Icc 2 u = J := by
        apply Finset.inter_eq_left.mpr
        intro i hi
        have := Finset.mem_Icc.mp (sub hi)
        exact Finset.mem_Icc.mpr ⟨by by_contra! h; exact no ((by omega : i=1) ▸ hi),this.2⟩
      rw [eq] at h
      exact exc.not_ge (h.trans (countMono _ (by omega)))
    have h := cap 1 (u-1) le_rfl (by omega) (by omega) (by omega)
    have eq : J ∩ Finset.Icc 1 (u-1) = J.erase u := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_Icc,Finset.mem_erase]
      have h : i ∈ J → 1 ≤ i ∧ i ≤ u := fun hi => Finset.mem_Icc.mp (sub hi)
      by_cases hi : i ∈ J
      · have := h hi
        simp only [hi,true_and,and_true]; omega
      · simp [hi]
    rw [eq,show u-1-1+1=u-1 by omega] at h
    have mono := countMono 1 (by omega : u-1 ≤ u)
    have last : u ∈ J := by
      by_contra no
      rw [Finset.erase_eq_of_notMem no] at h
      omega
    rw [Finset.card_erase_of_mem last] at h
    obtain ⟨i,hi,hn⟩ := two u long (by omega) splitCost J sub first last (by omega) cap
      ⟨_,Nat.factorial_pos _,lift_pattern u v hv v50 J (fun i hi => by simp [J,hi])⟩ v hv
    exact hn (hits i hi)

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1.H2 := by
  intro one two u v hu hv _ _ _
  have h := windows one two u v (by omega) (by omega) hv
  rw [Nat.add_comm u v,prefix_add v u]
  omega

/-- Recover the unrestricted subadditivity statement for lengths ≥49
using the already merged tail reduction. -/
lemma unrestricted (h : OMA.R_mo_388795_R1_H2_R1.H2) :
    OMA.R_mo_388795_R1.H2 := by
  apply OMA.R_mo_388795_R1_H2_R1.main _ h
  intro a L ha hL
  rw [show a+L-1=a-1+L by omega]
  have h1 : a-1+1=a := by omega
  have b := wheel.1 (a-1) L (by omega)
  rw [h1] at b
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at hL
  exact b (by omega) (by omega)

lemma window_of_target (h : OMA.R_mo_388795_R1_H2_R1.H2) {u v : ℕ}
    (hu : 49 ≤ u) (hv : u ≤ v) : C (v+1) (v+u) ≤ C 1 u := by
  have b := unrestricted h u v hu hv
  rw [Nat.add_comm u v,prefix_add v u] at b
  omega

lemma needed_one (h : OMA.R_mo_388795_R1_H2_R1.H2) : H1 := by
  intro a ha j hj
  let S := ({0,j,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ)
  have jh : j=1 ∨ j=48 := hj.imp And.left And.left
  have size : S.card = 15 := by rcases jh with rfl|rfl <;> unfold S <;> decide +kernel
  by_contra! all
  have lower : S.card ≤ C a (a+49) := by
    apply Finset.card_le_card_of_injOn (fun i => a+i)
    · intro i hi
      change i ∈ S at hi
      have le : i ≤ 49 := by
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right ..,Nat.add_le_add_left le a⟩,all i hi⟩
    · intro _ _ _ _ e
      exact Nat.add_left_cancel e
  have top := window_of_target h (by decide : 49 ≤ 50) (by omega : 50 ≤ a-1)
  rw [show a-1+1=a by omega,show a-1+50=a+49 by omega,
    show C 1 50 = 14 by decide +kernel] at top
  omega

lemma needed_two (h : OMA.R_mo_388795_R1_H2_R1.H2) : H2 := by
  intro u hu _ _ J sub _ _ size _ _ v hv
  by_contra! hits
  have low : J.card ≤ C (v+1) (v+u) := by
    rw [← translate]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨sub hi,hits i hi⟩)
  have := window_of_target h (by omega : 49 ≤ u) hv
  omega

theorem criterion : OMA.R_mo_388795_R1_H2_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨needed_one h,needed_two h⟩,fun h => main h.1 h.2⟩

end OMA.R_mo_388795_R1_H2_R1_H2_R2
