import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. High valuations from a count and a binary length tail

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 . Apache 2.0.
Target R1.H1.R1.H1.R1.H2 from #400372.
Uses #392646 (@MonMothma1ABY), #400372, and ideas from #344571
and earlier class-growth work by Liuning Peng with Antigravity.

For every t >= 1, the number of terms at levels >= 8t is at most
192 times the total binary length of *distinct actual odd entries*
having at least t bits. The proof charges an earlier odd entry
either directly or via a separated copy. A three-term maximum of
the actual bit lengths, with age penalties, pays for all other
large terms. Neither a power of the time scale nor a repeated-ray
multiplicity enters the cost.

At t = 2^(d-3), split the sum at binary length 2^d. The shorter
part needs just a count, the longer part needs its total bit length.
Both estimates are open. The earlier #403426 bounds would imply them
eventually, via 384 * 3^d <= 5^d and 384 * 9^d <= 10^d. Here a single
large term need not obey that reduction's pointwise envelope.
-/
namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R3

open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    384 * ((terms (11^d)).toFinset.filter (fun x =>
      Odd x ∧ 2^(d-3) ≤ Nat.log 2 x + 1 ∧ Nat.log 2 x + 1 ≤ 2^d)).card ≤ 5^d

def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    384 * (∑ x ∈ (terms (11^d)).toFinset.filter (fun x =>
      Odd x ∧ 2^d < Nat.log 2 x + 1), (Nat.log 2 x + 1)) ≤ 10^d

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
lemma level_bound (n t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
    ((Finset.range (n+2)).filter (fun m => 8*t₀ ≤ padicValNat 2 (a (m+2)))).card ≤
      192 * ∑ w ∈ (terms n).toFinset.filter (fun w => Odd w ∧ t₀ ≤ Nat.log 2 w + 1),
        (Nat.log 2 w + 1) := by
  let c (i : ℕ) := (a i).divMaxPow 2
  let e (i : ℕ) := padicValNat 2 (a i)
  let prod (m : ℕ) := (a (m+2)*a (m+3)).divMaxPow 2
  let inventory (m : ℕ) := (terms m).toFinset.filter Odd
  let colors (m r : ℕ) := (inventory m).filter (fun u => u%4=r)

  have rep (i : ℕ) : 2^(e i)*c i = a i := Nat.pow_padicValNat_mul_divMaxPow _ _

  have posit {i : ℕ} (h : 1 ≤ i) : 0 < a i := by
    by_cases ht : 2 ≤ i
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact positive _
    rw [show i=1 by omega]
    exact (show 0 < 1 by decide)

  have odd {i : ℕ} (h : 1 ≤ i) : Odd (c i) := core_odd (posit h)
  have ppos (m : ℕ) : 0 < prod m :=
    (core_odd (Nat.mul_pos (positive m) (positive (m+1)))).pos

  have from_terms {m i : ℕ} (hi : 1 ≤ i) (ht : i ≤ m+3) : a i ∈ terms m := by
    have hh := mem_index (n := m) (i := i-1) (by omega)
    rwa [Nat.sub_add_cancel hi] at hh

  have in_stock {m i : ℕ} (hi : 1 ≤ i) (ht : i ≤ m+3) : c i ∈ inventory m := by
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,odd hi⟩
    apply core_mem _ _ (e i) (odd hi).pos
    rw [rep]
    exact from_terms hi ht

  have stock_mono {m n : ℕ} (h : m ≤ n) : inventory m ⊆ inventory n := by
    intro x hx
    obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((stable h).subset (List.mem_toFinset.mp hx)),ho⟩

  have plain_test (m u : ℕ) :
      IsFibbinary (u * (a (m+2)*a (m+3))) ↔ IsFibbinary (u*prod m) := by
    let p := a (m+2)*a (m+3)
    have he : u*p = u*prod m * 2^padicValNat 2 p := by
      unfold prod
      rw [mul_assoc,mul_comm _ (2^_),Nat.pow_padicValNat_mul_divMaxPow]
    change IsFibbinary (u*p) ↔ _
    rw [he,fib_scale]

  have win_test (m : ℕ) : IsFibbinary (c (m+4) * prod m) := by
    apply (plain_test m _).mp
    apply (fib_scale _ (e (m+4))).mp
    rw [show c (m+4)*(a (m+2)*a (m+3))*2^e (m+4) =
      (2^e (m+4)*c (m+4))*a (m+3)*a (m+2) by ring,rep]
    exact (choice_spec m).2.2

  have cheaper {m u : ℕ} (hu : 0 < u) (ha : u < a (m+4))
      (hf : IsFibbinary (u*prod m)) : u ∈ terms m := by
    by_contra hm
    exact ha.not_ge (winner hu hm ((plain_test m _).mpr hf)).2

  have same_color (m : ℕ) : c (m+4)%4 = prod m %4 := by
    have hh := (pattern (m+2)).1
    have hp := residue m
    change c (m+4)%4 = _ at hh
    change prod m %4 = _ at hp
    rw [hh,hp]
    split_ifs <;> omega

  have compatible_color {x m : ℕ} (hx : 0 < x)
      (hf : IsFibbinary (x*(a (m+2)*a (m+3)))) :
      x.divMaxPow 2 % 4 = prod m %4 := by
    have h := core_fib hf
    have ht : 0 < a (m+2)*a (m+3) := Nat.mul_pos (positive m) (positive (m+1))
    rw [core_mul hx ht] at h
    let z := x.divMaxPow 2 * prod m
    have ho : Odd z := (core_odd hx).mul (core_odd ht)
    have he := (fib_bits z).mp h 0
    have h0 := Nat.odd_iff.mp ho
    rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq] at he
    simp [h0] at he
    have h4 : z%4 = 1 := by omega
    rw [show z = x.divMaxPow 2 * prod m by rfl,Nat.mul_mod] at h4
    have hx' := Nat.odd_iff.mp (core_odd hx)
    rcases (show x.divMaxPow 2 % 4 = 1 ∨ x.divMaxPow 2 % 4 = 3 by omega) with hh|hh <;>
      rw [hh] at h4 ⊢ <;> omega

  have witness (m : ℕ) : ∃ j, 1 ≤ j ∧ j ≤ m+3 ∧
      c j%4 = c (m+4)%4 ∧ a (m+4) ≤ 2 * a j := by
    let T := (terms m).toFinset.filter (fun x =>
      0 < x ∧ IsFibbinary (x*(a (m+2)*a (m+3))))
    have ht : T.Nonempty := by
      cases m with
      | zero =>
        refine ⟨3,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [terms]),by decide,?_⟩⟩
        rw [two,three]; unfold IsFibbinary;decide
      | succ m =>
        refine ⟨a (m+2),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
          (from_terms (by omega) (by omega)),positive m,?_⟩⟩
        rw [show a (m+2)*(a (m+1+2)*a (m+1+3)) = a (m+4)*a (m+3)*a (m+2) by ring]
        exact (choice_spec m).2.2
    let x := T.max' ht
    obtain ⟨hx,⟨hp,hf⟩⟩ := Finset.mem_filter.mp (T.max'_mem ht)
    have hh : x ∈ terms m := List.mem_toFinset.mp hx
    have hpos : 0 < x := hp
    have hd : IsFibbinary ((2*x)*(a (m+2)*a (m+3))) := by
      rw [mul_assoc,fib_double]; exact hf
    have hnm : 2*x ∉ terms m := by
      intro hh'
      have hm : 2*x ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh',by omega,hd⟩
      have hle : 2*x ≤ x := Finset.le_max' T _ hm
      omega
    have hle := (winner (by omega : 0 < 2*x) hnm hd).2
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hh
    have hj' : j < m+3 := by rwa [← len]
    have hev : a (j+1) = x := (at_index hj).trans he
    refine ⟨j+1,by omega,by omega,?_,by rwa [hev]⟩
    rw [same_color]
    unfold c
    rw [hev]
    exact compatible_color hpos hf

  have local_double (m : ℕ) :
      ∃ j : ℕ, m+1 ≤ j ∧ j ≤ m+3 ∧ a (m+4) ≤ 2 * a j := by
    by_cases h : m < 3
    · obtain ⟨j,hj,hb,_,ha⟩ := witness m
      by_cases hh : m+1 ≤ j
      · exact ⟨j,hh,hb,ha⟩
      refine ⟨m+1,le_rfl,by omega,ha.trans (Nat.mul_le_mul_left 2 ?_)⟩
      rcases (show (j=1 ∧ m=1) ∨ (j=1 ∧ m=2) ∨ (j=2 ∧ m=2) by omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [show a 1 = 1 by rfl,two,three]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
    let T := (terms (i+3)).toFinset.filter (fun x => 0 < x ∧ x ∉ terms i ∧
      IsFibbinary (x * (a (i+5)*a (i+6))))
    have ht : T.Nonempty := by
      refine ⟨a (i+4),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (from_terms (by omega)
        (by omega)),(choice_spec i).1,(choice_spec i).2.1,?_⟩⟩
      rw [show a (i+4)*(a (i+5)*a (i+6)) = a (i+6)*a (i+5)*a (i+4) by ring]
      exact (choice_spec (i+2)).2.2
    let x := T.max' ht
    have hmem : x ∈ T := T.max'_mem ht
    obtain ⟨hx,hp,hn,hf⟩ := Finset.mem_filter.mp hmem
    have hd : IsFibbinary ((2*x)*(a (i+5)*a (i+6))) := by rw [mul_assoc,fib_double];exact hf
    have hnm : 2*x ∉ terms (i+3) := by
      intro he
      have hbig : 2*x ∈ T := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr he,by omega,fun h' => hn (down i x hp h'),hd⟩
      have he' : 2*x ≤ x := Finset.le_max' T _ hbig
      omega
    have ha := (winner (by omega : 0 < 2*x) hnm hd).2
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hj' : j < i+3+3 := by rwa [← len]
    have hev : a (j+1) = x := (at_index hj).trans he
    have hj1 : i+3+1 ≤ j+1 := by
      by_contra! hlt
      exact hn (hev ▸ from_terms (m:=i) (i:=j+1) (by omega) (by omega))
    exact ⟨j+1,hj1,by omega,by rwa [hev]⟩

  let bits (x : ℕ) := Nat.log 2 x + 1
  let b (i : ℕ) := bits (a i)
  let u (i : ℕ) := bits (c i)

  have bit_le {x t : ℕ} (hx : x < 2^t) (ht : 1 ≤ t) : bits x ≤ t := by
    by_cases h : x=0
    · simp [h,bits,ht]
    exact Nat.log_lt_of_lt_pow h hx

  have mul_bits (x y : ℕ) : bits (x*y) ≤ bits x + bits y := by
    have hx : x < 2^bits x := Nat.lt_pow_succ_log_self (by decide) _
    have hy : y < 2^bits y := Nat.lt_pow_succ_log_self (by decide) _
    apply bit_le _ (by unfold bits;omega)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy

  have bit_rep {i : ℕ} (hi : 1 ≤ i) : b i = e i + u i := by
    have hpos := (odd hi).pos
    have hh (n : ℕ) : bits (2^n*c i) = n+u i := by
      induction n with
      | zero => simp [u]
      | succ n ih =>
        unfold bits at ih ⊢
        rw [pow_succ',show 2*2^n*c i = (2^n*c i)*2 by ring,
          Nat.log_mul_base (by decide) (by positivity)]
        omega
    unfold b
    rw [← rep i]
    exact hh _

  have bit_growth (m : ℕ) : b (m+4) ≤ max (b (m+1)) (max (b (m+2)) (b (m+3))) + 1 := by
    obtain ⟨j,hj,hb,ha⟩ := local_double m
    have hp := posit (i:=j) (by omega)
    have hh := Nat.log_mono_right (b:=2) ha
    rw [mul_comm,Nat.log_mul_base (by decide) (by positivity)] at hh
    have hl : b (m+4) ≤ b j + 1 := by unfold b bits;omega
    rcases (show j=m+1 ∨ j=m+2 ∨ j=m+3 by omega) with rfl|rfl|rfl <;> omega

  -- As in Bound.prior_odd, keeping the exact code for the earlier value.
  have prior_exact {m : ℕ} (h : 4 * c (m+4) * prod m < 2^e (m+4)) :
      ∃ w ∈ colors m (c (m+4)%4), a (m+4) < 2*w ∧ w = (2^(e (m+4)-1)+1)*c (m+4) := by
    let u := c (m+4)
    let p := prod m
    have hu : Odd u := odd (by omega)
    have hu0 := hu.pos
    have hp : 0 < p := ppos _
    have hm : 4 ≤ 4*u*p := by rw [mul_assoc];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hu0 hp)
    have h3 : 2 ≤ e (m+4) := by
      by_contra! hlt
      have hh : 2^e (m+4) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      change 4*u*p < _ at h
      omega
    let t := e (m+4)-1
    have he : e (m+4) = t+1 := by unfold t;omega
    have hgap : 2*(u*p) < 2^t := by
      change 4*u*p < _ at h
      rw [he,pow_succ,mul_assoc] at h
      omega
    have ht : 2 ≤ t := by
      have hh : 1 ≤ u*p := Nat.mul_pos hu0 hp
      by_contra! hl
      have : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let w := (2^t+1)*u
    have hw : w < a (m+4) := by
      have hlt : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
      rw [← rep (m+4),he,pow_succ]
      exact Nat.mul_lt_mul_of_pos_right (by omega : 2^t+1 < 2^t*2) hu0
    have hmod : w%4 = u%4 := by
      have hd : 4 ∣ 2^t := pow_dvd_pow 2 ht
      obtain ⟨b,hb⟩ := hd
      unfold w
      rw [hb,add_mul,one_mul,mul_assoc,Nat.mul_add_mod_self_left]
    have ho : Odd w := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hu;omega)
    have hf : IsFibbinary (w*prod m) := by
      have hf0 := win_test m
      rw [show w*prod m = u*p + 2^t*(u*p) by change (2^t+1)*u*p=_;ring]
      exact fib_join hf0 hf0 hgap
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (cheaper ho.pos hw hf),ho⟩,hmod⟩,?_,rfl⟩
    have hh : a (m+4) = (2^t*2)*u := by rw [← rep (m+4),he,pow_succ]
    unfold w
    rw [hh]
    nlinarith

  let stock (N t : ℕ) := (inventory N).filter (fun x => t ≤ bits x)
  let mass (N t : ℕ) := ∑ x ∈ stock N t, bits x

  let code (w : ℕ) : Finset ℕ :=
    let E := Finset.range (8*bits w)
    E.image (fun e => 2^e*w) ∪ E.image (fun e => 2^e*(w/(2^(e-1)+1)))

  let pool (N t : ℕ) := (stock N t).biUnion code

  have pool_card (N t : ℕ) : (pool N t).card ≤ 16 * mass N t := by
    have hb (w : ℕ) : (code w).card ≤ 16 * bits w := by
      unfold code
      dsimp only
      apply (Finset.card_union_le _ _).trans
      apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
      rw [Finset.card_range]
      omega
    unfold pool mass
    rw [Finset.mul_sum]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun w _ => hb w))

  have ordinary {N t i : ℕ} (hi : 1 ≤ i) (hN : i ≤ N+3)
      (hu : t ≤ u i) (he : e i < 8*u i) : a i ∈ pool N t := by
    apply Finset.mem_biUnion.mpr
    refine ⟨c i,Finset.mem_filter.mpr ⟨in_stock hi hN,hu⟩,Finset.mem_union.mpr (.inl ?_)⟩
    exact Finset.mem_image.mpr ⟨e i,Finset.mem_range.mpr he,rep i⟩

  have copy_code {N t m : ℕ} (hm : m<N) (ht : 1 ≤ t) (hb : 8*t < b (m+4))
      (he : 4*c (m+4)*prod m < 2^e (m+4)) : a (m+4) ∈ pool N t := by
    obtain ⟨w,hw,hl,hwc⟩ := prior_exact he
    have hmem := stock_mono hm.le (Finset.mem_filter.mp hw).1
    have hp : 0 < w := (Finset.mem_filter.mp hmem).2.pos
    have hg := Nat.log_mono_right (b:=2) hl.le
    rw [mul_comm,Nat.log_mul_base (by decide) (by positivity)] at hg
    have hlen : b (m+4) ≤ bits w+1 := by unfold b bits; omega
    have hrep := bit_rep (i:=m+4) (by omega)
    have he' : e (m+4) < 8*bits w := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨w,Finset.mem_filter.mpr ⟨hmem,by omega⟩,Finset.mem_union.mpr (.inr ?_)⟩
    apply Finset.mem_image.mpr
    refine ⟨e (m+4),Finset.mem_range.mpr he',?_⟩
    rw [hwc,Nat.mul_div_cancel_left _ (by positivity),rep]

  have tiny {N t i : ℕ} (hi : 1 ≤ i) (hN : i ≤ N+3)
      (h : a i ∉ pool N t) : 8*u i ≤ max (8*t) (b i) := by
    by_cases hu : t ≤ u i
    · have he : 8*u i ≤ e i := le_of_not_gt (fun hl => h (ordinary hi hN hu hl))
      have := bit_rep hi
      omega
    · omega

  have big_drop {N t m : ℕ} (hm : m<N) (ht : 1 ≤ t)
      (hb : 8*t < b (m+4))
      (h₁ : a (m+2) ∉ pool N t) (h₂ : a (m+3) ∉ pool N t) (h₃ : a (m+4) ∉ pool N t) :
      b (m+4)+4 ≤ max (b (m+2)) (b (m+3)) := by
    have h₀ : 2^e (m+4) ≤ 4*c (m+4)*prod m := by
      exact le_of_not_gt (fun hl => h₃ (copy_code hm ht hb hl))
    have hprod : prod m = c (m+2)*c (m+3) := core_mul (positive m) (positive (m+1))
    rw [hprod] at h₀
    have he := Nat.le_log_of_pow_le (by decide : 1<2) h₀
    have h4 : bits 4 = 3 := by decide
    have hmul := mul_bits (4*c (m+4)) (c (m+2)*c (m+3))
    have hleft := mul_bits 4 (c (m+4))
    have hright := mul_bits (c (m+2)) (c (m+3))
    have hrep := bit_rep (i:=m+4) (by omega)
    have ha := tiny (by omega) (by omega) h₁
    have hc := tiny (by omega) (by omega) h₂
    have hd := tiny (by omega) (by omega) h₃
    have he' : e (m+4) < bits (4*c (m+4)*(c (m+2)*c (m+3))) := Nat.lt_succ_of_le he
    unfold u at ha hc hd hrep
    omega

  let height (t m : ℕ) :=
    max (b (m+1)-(8*t+2)) (max (b (m+2)-(8*t+1)) (b (m+3)-8*t))

  let big (t i : ℕ) : ℕ := if 8*t < b i then 1 else 0
  let mark (N t i : ℕ) : ℕ := if a i ∈ pool N t then 1 else 0

  have account {N t m : ℕ} (ht : 1 ≤ t) (hm : m<N) :
      height t (m+1) + big t (m+4) ≤ height t m +
        4 * (mark N t (m+2) + mark N t (m+3) + mark N t (m+4)) := by
    have hs := bit_growth m
    have hd := big_drop hm ht
    unfold height
    change max (b (m+2)-(8*t+2)) (max (b (m+3)-(8*t+1)) (b (m+4)-8*t)) + _ ≤ _
    have hg : max (b (m+2)-(8*t+2)) (max (b (m+3)-(8*t+1)) (b (m+4)-8*t)) ≤
        max (b (m+1)-(8*t+2)) (max (b (m+2)-(8*t+1)) (b (m+3)-8*t)) + 3 := by omega
    by_cases h : 1 ≤ mark N t (m+2) + mark N t (m+3) + mark N t (m+4)
    · unfold big;split <;> omega
    have hno (i : ℕ) (hh : mark N t i = 0) : a i ∉ pool N t := by
      intro hin
      simp [mark,hin] at hh
    unfold big
    split
    · rename_i hx
      have := hd hx (hno _ (by omega)) (hno _ (by omega)) (hno _ (by omega))
      omega
    · omega

  have marks (N t n s : ℕ) :
      (∑ m ∈ Finset.range n, mark N t (m+s+2)) ≤ (pool N t).card := by
    let A := (Finset.range n).filter (fun m => a (m+s+2) ∈ pool N t)
    have he : (∑ m ∈ Finset.range n, mark N t (m+s+2)) = A.card := by
      calc
        _ = ∑ _m ∈ A, (1:ℕ) := by unfold A mark;rw [Finset.sum_filter]
        _ = _ := by simp
    rw [he]
    apply Finset.card_le_card_of_injOn (fun m => a (m+s+2))
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · intro i _ j _ h
      have he : i+s=j+s := injective_shift h
      omega

  have tall (N t : ℕ) (ht : 1 ≤ t) :
      (∑ m ∈ Finset.range N, big t (m+4)) ≤ 12 * (pool N t).card := by
    let cost (m : ℕ) := mark N t (m+2)+mark N t (m+3)+mark N t (m+4)
    have hsum (n : ℕ) (hn : n ≤ N) :
        height t n + (∑ m ∈ Finset.range n, big t (m+4)) ≤ 4 * ∑ m ∈ Finset.range n, cost m := by
      induction n with
      | zero =>
        have he : height t 0 = 0 := by
          have h1 : b 1 = 1 := by unfold b;rw [show a 1=1 by rfl];decide
          have h2 : b 2 = 2 := by unfold b;rw [two];decide
          have h3 : b 3 = 2 := by unfold b;rw [three];decide
          change max (b 1-(8*t+2)) (max (b 2-(8*t+1)) (b 3-8*t))=0
          omega
        simp [he]
      | succ n ih =>
        have hh : height t (n+1) + big t (n+4) ≤ height t n + 4 * cost n := account ht hn
        have hi := ih (by omega)
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        omega
    have hh := hsum N le_rfl
    unfold cost at hh
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
    have h1 : (∑ m ∈ Finset.range N, mark N t (m+2)) ≤ (pool N t).card := marks N t N 0
    have h2 : (∑ m ∈ Finset.range N, mark N t (m+3)) ≤ (pool N t).card := marks N t N 1
    have h3 : (∑ m ∈ Finset.range N, mark N t (m+4)) ≤ (pool N t).card := marks N t N 2
    omega

  have big_sum (N t : ℕ) (ht : 1 ≤ t) :
      (∑ m ∈ Finset.range (N+2), big t (m+2)) ≤ 12 * (pool N t).card := by
    rw [add_comm N 2,Finset.sum_range_add]
    have h2 : b 2 = 2 := by unfold b;rw [two];decide
    have h3 : b 3 = 2 := by unfold b;rw [three];decide
    have hz : (∑ m ∈ Finset.range 2, big t (m+2)) = 0 := by
      rw [Finset.sum_range_succ,Finset.sum_range_one]
      change big t 2 + big t 3 = 0
      unfold big;split_ifs <;> omega
    rw [hz,zero_add]
    simp_rw [show ∀ i : ℕ, 2+i+2=i+4 from fun i => by omega]
    exact tall N t ht

  have valuation_count (N t : ℕ) (ht : 1 ≤ t) :
      ((Finset.range (N+2)).filter (fun m => 8*t ≤ e (m+2))).card ≤ 192 * mass N t := by
    let S := (Finset.range (N+2)).filter (fun m => 8*t ≤ e (m+2))
    have h : S.card ≤ ∑ m ∈ Finset.range (N+2), big t (m+2) := by
      have he : S.card = ∑ _m ∈ S, (1:ℕ) := by simp
      rw [he]
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro m _
      have hr := bit_rep (i:=m+2) (by omega)
      have hu : 1 ≤ u (m+2) := by unfold u bits;omega
      unfold big;split_ifs <;> omega
    exact h.trans ((big_sum N t ht).trans
      ((Nat.mul_le_mul_left 12 (pool_card N t)).trans_eq (by ring)))

  have hfin := valuation_count n t₀ ht₀
  simpa only [mass,stock,inventory,bits,Finset.filter_filter,e] using hfin

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨D,hD⟩ ⟨E,hE⟩
  refine ⟨D+E+3,fun d hd => ?_⟩
  let t := 2^(d-3)
  let A := (terms (11^d)).toFinset.filter (fun x => Odd x ∧ t ≤ Nat.log 2 x + 1)
  let L := A.filter (fun x => Nat.log 2 x + 1 ≤ 2^d)
  let R := A.filter (fun x => ¬ Nat.log 2 x + 1 ≤ 2^d)
  have hL : 384 * L.card ≤ 5^d := by
    have h := hD d (by omega)
    simpa only [L,A,t,Finset.filter_filter,and_assoc] using h
  have hr : 384 * (∑ x ∈ R, (Nat.log 2 x+1)) ≤ 10^d := by
    apply le_trans _ (hE d (by omega))
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx,ho,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,ho,by omega⟩
  have hl : 384 * (∑ x ∈ L, (Nat.log 2 x+1)) ≤ 10^d := by
    calc
      _ ≤ 384 * (∑ _x ∈ L, 2^d) := Nat.mul_le_mul_left _
        (Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2)
      _ = 384 * L.card * 2^d := by simp [mul_assoc]
      _ ≤ 5^d * 2^d := Nat.mul_le_mul_right _ hL
      _ = _ := (mul_pow 5 2 d).symm
  have hs : (∑ x ∈ L, (Nat.log 2 x+1)) + (∑ x ∈ R, (Nat.log 2 x+1)) =
      ∑ x ∈ A, (Nat.log 2 x+1) :=
    Finset.sum_filter_add_sum_filter_not A (fun x => Nat.log 2 x + 1 ≤ 2^d) _
  have hh := level_bound (11^d) t (by unfold t;exact Nat.one_le_pow _ _ (by decide))
  have he : 8*t = 2^d := by
    unfold t
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(d-3)=d by omega]
  rw [he] at hh
  exact hh.trans (show 192 * (∑ x ∈ A, (Nat.log 2 x+1)) ≤ 10^d by omega)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R3
