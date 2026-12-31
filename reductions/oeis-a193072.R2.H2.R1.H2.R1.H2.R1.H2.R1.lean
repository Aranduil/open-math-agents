import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1

/-
Write G(p,e) = 1 + p + ... + p^(2e) and D(p,e) = p^(2e).
We use the geometric sum criterion of @ddanila and the ratio search
and prime chains of @MonMothma1ABY in the preceding reductions.

Theorem of_no_balance reverses every search move. A terminal equality
gives b times the product of G equal to w times the product of D on
a set Z of distinct odd primes containing w. Write k for its size and
g for the positive exponents. Put E = sum of g(p)-1 away from w.

Two features of the reduction make E a useful size parameter.
* degreeTwo proves 2 ≤ E and k ≤ 8+9E. It disposes of the entire
  E = 0 and E = 1 families with no restriction on g(w).
* On a minimal support, outer bounds g(w) by k*(6E+10)^(k-1).
  The other exponents are at most E+1.

There are only finitely many tests at each fixed E. In H1 the exponents
determine every prime and the final ratio. If a new prime is needed,
always take the least unused prime dividing the current numerator.
In H2 only the primes with exponent at least two have to be chosen.
Every other prime is recovered from their product of G. The bounds
on w and N give bounds on all prime labels since G(p,e) > p for e > 0.
The values of g outside H play no role in that test.

Both uniform exclusions are still open. The proof uses no numerical
search beyond the explicit certificates checked below.
-/

/-- With 3 present, try a positive exponent at 3 and a word of subsequent exponents. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ es : List ℕ, (∀ e ∈ es, 0 < e) →
    let move := fun (z : ℕ × ℕ) (e : ℕ) =>
      let S := z.1.primeFactors \ z.2.primeFactors
      if h : S.Nonempty then
        let p := S.min' h
        (z.1 * ∑ i ∈ range (2*e+1), p^i, z.2 * p^(2*e))
      else z
    let z := es.foldl move (∑ i ∈ range (2*a+1), 3^i, 3^(2*a))
    let w := z.1 / Nat.gcd z.1 z.2
    let d := z.2.factorization w / 2
    let E := (a-1) + (es.map (fun e => e-1)).sum - (d-1)
    let k := es.length + 1
    z.2.primeFactors.card = k → 3 < w → 2 ≤ E → k ≤ 8+9*E →
      d ≤ k*(6*E+10)^es.length → w ∉ z.2.primeFactors

/-- Without 3, reconstruct the primes occurring just once from the repeated primes. -/
def H2 : Prop :=
  ∀ H : Finset ℕ, 2 ≤ H.card → ∀ g : ℕ → ℕ,
    (∀ p ∈ H, p.Prime ∧ 3 < p ∧ 2 ≤ g p) →
    let A := ∏ p ∈ H, ∑ i ∈ range (2*g p+1), p^i
    let S := A.primeFactors \ H
    (∀ r ∈ S, 5 ≤ r ∧ r%3=2 ∧ (r^2+r+1).primeFactors ⊆ H) →
    let Z := H ∪ S
    let f := fun p => if p ∈ H then g p else 1
    let L := ∏ p ∈ Z, p^(2*f p)
    let N := A * ∏ r ∈ S, (r^2+r+1)
    let w := N / Nat.gcd N L
    let E := ∑ p ∈ Z.erase w, (f p-1)
    let k := Z.card
    let B := ∏ p ∈ Z.erase w, 2*f p
    let J := ∏ p ∈ Z, (2*f p+2)
    3 < w → 2 ≤ E → k ≤ 8+9*E → f w ≤ k*(6*E+10)^(k-1) →
      w^2 ≤ (2*k+1)^B → N ≤ w^J → w ∉ Z

/- A certificate records the selected primes and the already fixed exponents.
   The equality in lastEq supplies the last missing exponent. -/
theorem lastEq :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {p c d e : ℕ} (_hp : 1 < p)
      (_hl : d*(p-1) < c*p)
      (_h : (c*p - d*(p-1))*p^(2*e+1) = c*p),
    c*geom p e = d*p^(2*e) := by
  intro geom p c d e hp hl h
  have h1 : c*p*p^(2*e+1) = c*p + d*(p-1)*p^(2*e+1) := by
    conv_rhs => lhs; rw [← h]
    rw [← add_mul, Nat.sub_add_cancel hl.le]
  have ht : geom p e * (p-1) + 1 = p^(2*e+1) := by
    unfold geom
    rw [block_id hp.le]
    have hh : 0 < p^(2*e+1) := pow_pos (by omega) _
    omega
  apply mul_right_cancel₀ (show p * (p-1) ≠ 0 from
    Nat.mul_ne_zero (by omega) (by omega))
  calc
    _ = c*p*(geom p e * (p-1)) := by ring
    _ = d*(p-1)*p^(2*e+1) := by
      conv_lhs at h1 => rhs; rw [← ht]
      rw [mul_add, mul_one] at h1
      exact Nat.add_right_cancel (by rw [h1, add_comm])
    _ = _ := by ring

theorem single :
    let St := ℕ × ℕ × ℕ × ℕ × Finset ℕ
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Good (p : ℕ) := p.Prime ∧ Odd p
    let certified (W : Finset ℕ) (c d m h : ℕ) (S : Finset ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ),
        S ⊆ Z ∧ Z.card = h + S.card ∧
        (∀ q ∈ Z, Good q ∧ 0 < g q ∧ (q ∈ S ∨ m < q)) ∧
        (∀ q ∈ W, m < q → q ∈ Z) ∧
        c*(∏ q ∈ Z, geom q (g q)) = d*(∏ q ∈ Z, q^(2*g q))
    let Can (W : Finset ℕ) (z : St) : Prop :=
      let (u,v,m,h,S) := z
      ∀ c d : ℕ, u = c*(∏ q ∈ S, q) → v = d*(∏ q ∈ S, (q-1)) →
        (∀ q ∈ S, Good q ∧ q ≤ m) → certified W c d m h S
    ∀ {W : Finset ℕ} {u v m p j : ℕ}
      (_hw : ∀ q ∈ W, q ≤ m) (_hl : v < u)
      (_hj : 3 ≤ j) (_ho : Odd j) (_hx : (u-v)*p^j = u),
    Can W (u,v,m,0,{p}) := by
  intro St geom Good certified Can W u v m p j hw hl hj ho hx c d hu hv hs
  obtain ⟨e,rfl⟩ := ho
  simp only [prod_singleton] at hu hv
  subst u
  subst v
  have hq := (hs p (mem_singleton_self _)).1
  have hepos : 0 < e := by omega
  refine ⟨{p},fun _ => e,Subset.rfl,by simp,?_,?_,?_⟩
  · intro q he
    obtain rfl := mem_singleton.mp he
    exact ⟨hq,hepos,Or.inl (mem_singleton_self _)⟩
  · intro q h hw'
    exact False.elim (hw'.not_ge (hw q h))
  · simpa only [prod_singleton] using lastEq hq.1.one_lt hl hx

theorem growCert :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Good (p : ℕ) := p.Prime ∧ Odd p
    let certified (W : Finset ℕ) (c d m h : ℕ) (S : Finset ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ),
        S ⊆ Z ∧ Z.card = h + S.card ∧
        (∀ q ∈ Z, Good q ∧ 0 < g q ∧ (q ∈ S ∨ m < q)) ∧
        (∀ q ∈ W, m < q → q ∈ Z) ∧
        c*(∏ q ∈ Z, geom q (g q)) = d*(∏ q ∈ Z, q^(2*g q))
    ∀ {W S : Finset ℕ} {c d m h p : ℕ}
      (_hp : p ∉ S) (_hm : m < p) (_hh : 0 < h)
      (_hw : ∀ q ∈ W, m < q → p ≤ q)
      (_hc : certified W c d p (h-1) (insert p S)),
    certified W c d m h S := by
  intro geom Good certified W S c d m h p hp hm hh hw hc
  obtain ⟨Z,g,hS,hZ,gg,ww,eq⟩ := hc
  rw [card_insert_of_notMem hp] at hZ
  refine ⟨Z,g,fun _ hq => hS (mem_insert_of_mem hq),by omega,?_,?_,eq⟩
  · intro q hq
    obtain ⟨pr,pos,h⟩ := gg q hq
    refine ⟨pr,pos,?_⟩
    rcases h with hi|hi
    · rcases mem_insert.mp hi with rfl|hq'
      · exact .inr hm
      · exact .inl hq'
    · exact .inr (hm.trans hi)
  · intro q hq hlt
    rcases eq_or_lt_of_le (hw q hq hlt) with rfl|ht
    · exact hS (mem_insert_self _ _)
    · exact ww q hq ht

theorem shrinkCert :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Good (p : ℕ) := p.Prime ∧ Odd p
    let certified (W : Finset ℕ) (c d m h : ℕ) (S : Finset ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ),
        S ⊆ Z ∧ Z.card = h + S.card ∧
        (∀ q ∈ Z, Good q ∧ 0 < g q ∧ (q ∈ S ∨ m < q)) ∧
        (∀ q ∈ W, m < q → q ∈ Z) ∧
        c*(∏ q ∈ Z, geom q (g q)) = d*(∏ q ∈ Z, q^(2*g q))
    ∀ {W S : Finset ℕ} {c d m h p e : ℕ}
      (_hp : p ∈ S) (_pr : Good p) (_hm : p ≤ m) (_he : 0 < e)
      (_hc : certified W (c*geom p e) (d*p^(2*e)) m h (S.erase p)),
    certified W c d m h S := by
  intro geom Good certified W S c d m h p e hp pr hm he hc
  obtain ⟨Z,g,hS,hZ,gg,ww,eq⟩ := hc
  have pn : p ∉ Z := by
    intro hi
    rcases (gg p hi).2.2 with h|h
    · exact notMem_erase _ _ h
    · exact h.not_ge hm
  let f := Function.update g p e
  have fe : f p = e := Function.update_self _ _ _
  have fg : ∀ q ∈ Z, f q = g q := by
    intro q hq
    exact Function.update_of_ne (show q ≠ p from fun e => pn (e ▸ hq)) _ _
  refine ⟨insert p Z,f,?_,?_,?_,?_,?_⟩
  · intro q hq
    by_cases qe : q = p
    · exact mem_insert.mpr (.inl qe)
    · exact mem_insert_of_mem (hS (mem_erase.mpr ⟨qe,hq⟩))
  · rw [card_insert_of_notMem pn,hZ,card_erase_of_mem hp]
    have := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
    omega
  · intro q hq
    rcases mem_insert.mp hq with rfl|hi
    · rw [fe]
      exact ⟨pr,he,.inl hp⟩
    · rw [fg q hi]
      obtain ⟨pq,pos,t⟩ := gg q hi
      exact ⟨pq,pos,t.imp_left (fun x => (mem_erase.mp x).2)⟩
  · exact fun q hq hlt => mem_insert_of_mem (ww q hq hlt)
  · have fa : (∏ q ∈ Z, geom q (f q)) = ∏ q ∈ Z, geom q (g q) :=
      prod_congr rfl (fun q hq => by rw [fg q hq])
    have fb : (∏ q ∈ Z, q^(2*f q)) = ∏ q ∈ Z, q^(2*g q) :=
      prod_congr rfl (fun q hq => by rw [fg q hq])
    rw [prod_insert pn,prod_insert pn,fe,fa,fb,← mul_assoc,← mul_assoc,eq]

theorem transport :
    let St := ℕ × ℕ × ℕ × ℕ × Finset ℕ
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Good (p : ℕ) := p.Prime ∧ Odd p
    let certified (W : Finset ℕ) (c d m h : ℕ) (S : Finset ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ),
        S ⊆ Z ∧ Z.card = h + S.card ∧
        (∀ q ∈ Z, Good q ∧ 0 < g q ∧ (q ∈ S ∨ m < q)) ∧
        (∀ q ∈ W, m < q → q ∈ Z) ∧
        c*(∏ q ∈ Z, geom q (g q)) = d*(∏ q ∈ Z, q^(2*g q))
    let Can (W : Finset ℕ) (z : St) : Prop :=
      let (u,v,m,h,S) := z
      ∀ c d : ℕ, u = c*(∏ q ∈ S, q) → v = d*(∏ q ∈ S, (q-1)) →
        (∀ q ∈ S, Good q ∧ q ≤ m) → certified W c d m h S
    let move (W : Finset ℕ) : St → Finset St :=
      fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ {W : Finset ℕ} {z z' : St}
      (_hz : z' ∈ move W z) (_ha : Can W z'),
    Can W z := by
  intro St geom Good certified Can move W z z' hz ha
  obtain ⟨u,v,m,h,S⟩ := z
  intro c d hu hv hs
  simp only [move] at hz
  split at hz
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨rng,pr,od,must,_⟩ := mem_filter.mp hp
    obtain ⟨pm,ub⟩ := mem_Ioc.mp rng
    have pn : p ∉ S := fun hh => pm.not_ge (hs p hh).2
    have hh : 0 < h := by
      by_contra! hn
      simp only [Nat.eq_zero_of_le_zero hn,zero_mul,Nat.zero_div] at ub
      exact pr.pos.not_ge ub
    refine growCert pn pm hh must (ha c d ?_ ?_ ?_)
    · rw [hu,prod_insert pn]
      ring
    · rw [hv,prod_insert pn]
      ring
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact ⟨⟨pr,od⟩,le_rfl⟩
      · exact ⟨(hs q hq).1,(hs q hq).2.trans pm.le⟩
  · obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨gp,pm⟩ := hs p hp
    have he1 : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
    refine shrinkCert hp gp pm he1 (ha (c*geom p e) (d*p^(2*e)) ?_ ?_ ?_)
    · have hu' : u = p * (c * ∏ q ∈ S.erase p, q) := by
        rw [hu,← S.mul_prod_erase (fun q => q) hp]
        ring
      rw [hu',Nat.mul_div_cancel_left _ gp.1.pos]
      unfold geom
      ring
    · have hv' : v = (p-1) * (d * ∏ q ∈ S.erase p, (q-1)) := by
        rw [hv,← S.mul_prod_erase (fun q => q-1) hp]
        ring
      rw [hv',Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt gp.1.one_lt)]
      ring
    · exact fun q hq => hs q (mem_erase.mp hq).2

theorem upstream :
    let St := ℕ × ℕ × ℕ × ℕ × Finset ℕ
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Good (p : ℕ) := p.Prime ∧ Odd p
    let certified (W : Finset ℕ) (c d m h : ℕ) (S : Finset ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ),
        S ⊆ Z ∧ Z.card = h + S.card ∧
        (∀ q ∈ Z, Good q ∧ 0 < g q ∧ (q ∈ S ∨ m < q)) ∧
        (∀ q ∈ W, m < q → q ∈ Z) ∧
        c*(∏ q ∈ Z, geom q (g q)) = d*(∏ q ∈ Z, q^(2*g q))
    let Can (W : Finset ℕ) (z : St) : Prop :=
      let (u,v,m,h,S) := z
      ∀ c d : ℕ, u = c*(∏ q ∈ S, q) → v = d*(∏ q ∈ S, (q-1)) →
        (∀ q ∈ S, Good q ∧ q ≤ m) → certified W c d m h S
    let move (W : Finset ℕ) : St → Finset St :=
      fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ {W : Finset ℕ} {a b : St} {l : ℕ}
      (_hm : b ∈ (fun T : Finset St => T.biUnion (move W))^[l] {a})
      (_hb : Can W b),
    Can W a := by
  intro St geom Good certified Can move W a b l hm hb
  induction l generalizing b with
  | zero =>
    obtain rfl := mem_singleton.mp hm
    exact hb
  | succ l ih =>
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hm
    exact ih hx (transport h hb)

theorem extract :
    let St := ℕ × ℕ × ℕ × ℕ × Finset ℕ
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let move (W : Finset ℕ) : St → Finset St :=
      fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    let Balance (w b k : ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ), Z.card = k ∧ w ∈ Z ∧
        (∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q) ∧
        b * (∏ q ∈ Z, geom q (g q)) = w * (∏ q ∈ Z, q^(2*g q))
    ∀ {w b k u v m p j : ℕ}
      (_pw : Nat.Prime w) (_hb : 0 < b)
      (_hm : (u,v,m,0,{p}) ∈
        (fun T : Finset St => T.biUnion (move (b*w).primeFactors))^[2*k-1]
           {(b,w,1,k,∅)})
      (_hw : ∀ q ∈ (b*w).primeFactors, q ≤ m) (_hl : v < u)
      (_hj : 3 ≤ j) (_ho : Odd j) (_hx : (u-v)*p^j = u),
    Balance w b k := by
  intro St geom move Balance w b k u v m p j pw hb hm hw hl hj ho hx
  have z := upstream hm (single hw hl hj ho hx)
  obtain ⟨Z,g,_,hc,hp,ww,he⟩ := z b w (by simp) (by simp) (by simp)
  have wh := Nat.mem_primeFactors.mpr
    ⟨pw,dvd_mul_left w b,(Nat.mul_pos hb pw.pos).ne'⟩
  refine ⟨Z,g,by simpa using hc,ww w wh pw.one_lt,?_,he⟩
  intro q hq
  obtain ⟨⟨pr,od⟩,pos,_⟩ := hp q hq
  exact ⟨pr,od,pos⟩

theorem of_no_balance :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let Balance (w b k : ℕ) : Prop :=
      ∃ (Z : Finset ℕ) (g : ℕ → ℕ), Z.card = k ∧ w ∈ Z ∧
        (∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q) ∧
        b * (∏ q ∈ Z, geom q (g q)) = w * (∏ q ∈ Z, q^(2*g q))
    ∀ (_H : ∀ (w b k : ℕ), w.Prime → 3 < w → 2 ≤ k → 0 < b → b < w →
        Odd b → ¬ Balance w b k),
    OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro geom Balance H w pw wh k hk b hb bo W _ _ _ next u v m p hr hw hl j hj ho hx
  obtain ⟨bp,bl⟩ := mem_Ico.mp hb
  exact H w b k pw wh hk bp bl bo (extract pw bp hr hw hl hj ho hx)

/- Bound the surplus prime by comparing ordinary and weighted products.
   Increase a common cap on the weights. Two equal vectors of remainders
   give a difference that balances every valuation away from w exactly. -/
section Records
variable (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ)

theorem topBound :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ (m q : ℕ),
    top Z w D A m q ≤ m := by
  intro incoming fits top m q
  classical
  exact Nat.findGreatest_le _

theorem topHit :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ (m q : ℕ),
    ∃ x, fits Z w D A m x ∧ x q = top Z w D A m q := by
  intro incoming fits top m q
  classical
  apply Nat.findGreatest_spec (P := fun n => ∃ x, fits Z w D A m x ∧ x q = n) (Nat.zero_le m)
  exact ⟨fun _ => 0, fun p => ⟨Nat.zero_le m, fun _ => by simp⟩, rfl⟩

theorem topMax :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ {m : ℕ} {x : ℕ → ℕ} (_hx : fits Z w D A m x) (q : ℕ),
    x q ≤ top Z w D A m q := by
  intro incoming fits top m x hx q
  classical
  exact Nat.le_findGreatest (hx q).1 ⟨x,hx,rfl⟩

theorem inMono :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    ∀ {x y : ℕ → ℕ} (_h : ∀ p, x p ≤ y p) (q : ℕ),
    incoming Z A x q ≤ incoming Z A y q := by
  intro incoming x y h q
  exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (h i))

theorem topFits :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ (m : ℕ),
    fits Z w D A m (top Z w D A m) := by
  intro incoming fits top m q
  refine ⟨topBound Z w D A m q,?_⟩
  intro hq
  obtain ⟨x,hx,he⟩ := topHit Z w D A m q
  exact (Nat.mul_le_mul_left _ he.symm.le).trans
    (((hx q).2 hq).trans (inMono Z A (topMax Z w D A hx) q))

theorem topMono :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ {m n : ℕ} (_h : m ≤ n) (q : ℕ),
    top Z w D A m q ≤ top Z w D A n q := by
  intro incoming fits top m n h q
  have hv := topFits Z w D A m
  exact topMax Z w D A (m:=n) (x:=top Z w D A m)
    (fun p => ⟨(hv p).1.trans h,(hv p).2⟩) q

theorem topW :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ (m : ℕ),
    top Z w D A m w = m := by
  intro incoming fits top m
  let x : ℕ → ℕ := fun p => if p = w then m else 0
  have hx : fits Z w D A m x := by
    intro q
    by_cases h : q = w
    · subst q
      simp [x]
    · simp [x,h]
  exact le_antisymm (topBound Z w D A m w) (by simpa [x] using topMax Z w D A hx w)

theorem topQuot :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
      ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
    let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
      classical
      exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
    ∀ (_cap : ∀ q ∈ Z.erase w, (∑ p ∈ Z, A p q) ≤ D q)
      (_pos : ∀ q ∈ Z.erase w, 0 < D q)
      (m q : ℕ) (_hq : q ∈ Z.erase w),
    top Z w D A m q = incoming Z A (top Z w D A m) q / D q := by
  intro incoming fits top cap pos m q hq
  let x := top Z w D A m
  let y := Function.update x q (incoming Z A x q / D q)
  have le : x q ≤ incoming Z A x q / D q :=
    (Nat.le_div_iff_mul_le (pos q hq)).mpr
      (by rw [mul_comm]; exact (topFits Z w D A m q).2 hq)
  have le' : ∀ p, x p ≤ y p := by
    intro p
    by_cases h : p = q
    · subst p
      simpa [y] using le
    · simp [y,h]
  have bd : incoming Z A x q / D q ≤ m := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ ∑ p ∈ Z, m * A p q :=
        sum_le_sum fun p _ => Nat.mul_le_mul_right _ (topBound Z w D A m p)
      _ = _ := (mul_sum Z _ m).symm
      _ ≤ _ := by rw [mul_comm (D q)]; exact Nat.mul_le_mul_left m (cap q hq)
  have hy : fits Z w D A m y := by
    intro p
    by_cases h : p = q
    · subst p
      refine ⟨by simpa [y] using bd, fun _ => ?_⟩
      apply le_trans _ (inMono Z A le' q)
      simp only [y,Function.update_self]
      exact Nat.mul_div_le _ _
    · rw [show y p = x p from Function.update_of_ne h _ _]
      exact ⟨topBound Z w D A m p,fun hh =>
        ((topFits Z w D A m p).2 hh).trans (inMono Z A le' p)⟩
  exact le_antisymm le (by simpa [y,x] using topMax Z w D A hy q)

theorem collision (T : Finset ℕ)
    (pd : ∀ q ∈ T, 0 < D q) (f : ℕ → ℕ → ℕ) :
    ∃ m n : ℕ, m < n ∧ n ≤ (∏ q ∈ T, D q) ∧
      ∀ q ∈ T, f m q % D q = f n q % D q := by
  let B := ∏ q ∈ T, D q
  let F : Fin (B+1) → ((q : ↥T) → Fin (D q)) :=
    fun n q => ⟨f n q % D q,Nat.mod_lt _ (pd q q.property)⟩
  have hc : Fintype.card ((q : ↥T) → Fin (D q)) < Fintype.card (Fin (B+1)) := by
    simp only [Fintype.card_pi,Fintype.card_fin]
    rw [show (∏ q : ↥T, D q) = B from prod_attach T D]
    exact Nat.lt_succ_self _
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  have same (q : ℕ) (hq : q ∈ T) : f i q % D q = f j q % D q :=
    congrArg Fin.val (congrFun eq ⟨q,hq⟩)
  rcases lt_or_gt_of_ne ne with hl|hl
  · exact ⟨i,j,hl,Nat.le_of_lt_succ j.isLt,same⟩
  · exact ⟨j,i,hl,Nat.le_of_lt_succ i.isLt,fun q hq => (same q hq).symm⟩

theorem payVector :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    ∀ (_cap : ∀ q ∈ Z.erase w, (∑ p ∈ Z, A p q) ≤ D q)
      (_pos : ∀ q ∈ Z.erase w, 0 < D q),
    ∃ y : ℕ → ℕ, 0 < y w ∧ (∀ p, y p ≤ ∏ q ∈ Z.erase w, D q) ∧
         ∀ q ∈ Z.erase w, incoming Z A y q = D q * y q := by
  intro incoming cap pos
  let fits (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m : ℕ) (x : ℕ → ℕ) : Prop :=
    ∀ q, x q ≤ m ∧ (q ∈ Z.erase w → D q * x q ≤ incoming Z A x q)
  let top (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ := by
    classical
    exact Nat.findGreatest (fun n => ∃ x, fits Z w D A m x ∧ x q = n) m
  let x := top Z w D A
  let f := fun n => incoming Z A (x n)
  obtain ⟨m,n,lt,bd,same⟩ := collision D (Z.erase w) pos f
  let y := fun p => x n p - x m p
  refine ⟨y,?_,?_,?_⟩
  · have ok (i) : top Z w D A i w = i := topW Z w D A i
    simpa only [y,x,ok] using (Nat.sub_pos_of_lt lt)
  · intro p
    exact (Nat.sub_le _ _).trans ((topBound Z w D A n p).trans bd)
  intro q hq
  have hsum : incoming Z A y q + f m q = f n q := by
    unfold f incoming
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun p _ => ?_)
    dsimp only [y]
    rw [← add_mul,Nat.sub_add_cancel (topMono Z w D A lt.le p)]
  have qr (r : ℕ) : D q * x r q + f r q % D q = f r q := by
    rw [show x r q = f r q / D q from topQuot Z w D A cap pos r q hq]
    exact Nat.div_add_mod _ _
  have u := qr m
  rw [same q hq] at u
  have v := qr n
  rw [← u, ← add_assoc] at hsum
  have hres := Nat.add_right_cancel (hsum.trans v.symm)
  change incoming Z A y q = D q * (x n q - x m q)
  rw [Nat.mul_sub,← hres,Nat.add_sub_cancel]

variable (G : ℕ → ℕ)
theorem massPos :
    let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
    ∀ {F : ℕ → ℕ} (_hF : ∀ p ∈ Z, 0 < F p) (x : ℕ → ℕ),
    0 < mass Z F x := by
  intro mass F hF x
  exact Finset.prod_pos (fun p hp => pow_pos (hF p hp) _)

theorem massVal :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
    ∀ (_hG : ∀ p ∈ Z, 0 < G p) (x : ℕ → ℕ) (q : ℕ),
    (mass Z G x).factorization q =
        incoming Z (fun i j => (G i).factorization j) x q := by
  intro incoming mass hG x q
  unfold mass incoming
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hG p hp).ne')]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem massPrime :
    let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
    ∀ (_hp : ∀ p ∈ Z, Nat.Prime p) (x : ℕ → ℕ) (q : ℕ),
    (mass Z (fun p => p^(D p)) x).factorization q =
        if q ∈ Z then D q * x q else 0 := by
  intro mass hp x q
  rw [massVal Z _ (fun p h => pow_pos (hp p h).pos _)]
  change (∑ p ∈ Z, x p * (p ^ D p).factorization q) = _
  by_cases hq : q ∈ Z
  · rw [if_pos hq, sum_eq_single_of_mem q hq]
    · simp [Nat.factorization_pow,(hp q hq).factorization_self,mul_comm]
    · intro p h ne
      simp [Nat.factorization_pow,(hp p h).factorization,Ne.symm ne]
  · rw [if_neg hq]
    apply sum_eq_zero
    intro p h
    have ne : p ≠ q := fun he => hq (he ▸ h)
    simp [Nat.factorization_pow,(hp p h).factorization,Ne.symm ne]

theorem valuationCap :
    ∀ (_hp : ∀ p ∈ Z, Nat.Prime p) (_hw : w ∈ Z)
      (_pg : ∀ p ∈ Z, 0 < G p)
      (_hd : (∏ p ∈ Z, G p) ∣ w * ∏ p ∈ Z, p^(D p)) (q : ℕ) (_hne : q ≠ w),
    (∑ p ∈ Z, (G p).factorization q) ≤ if q ∈ Z then D q else 0 := by
  intro hp hw pg hd q hne
  let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
  have hpos : 0 < ∏ p ∈ Z, p^(D p) :=
    prod_pos (fun p h => pow_pos (hp p h).pos _)
  have ht := (Nat.factorization_le_iff_dvd (prod_pos pg).ne'
    (Nat.mul_pos (hp w hw).pos hpos).ne').mpr hd q
  have h1 := massPrime Z D hp (fun _ => 1) q
  simp only [pow_one,mul_one] at h1
  rw [Nat.factorization_prod_apply (fun p h => (pg p h).ne'),
    Nat.factorization_mul (hp w hw).ne_zero hpos.ne', Finsupp.add_apply,
    h1,(hp w hw).factorization] at ht
  simpa [hne] using ht

theorem onlySurplus {M N : ℕ} (pw : Nat.Prime w) (hm : 0 < M) (hl : M < N)
    (h : ∀ q : ℕ, q ≠ w → N.factorization q = M.factorization q) :
    w * M ≤ N := by
  have hn := hm.trans hl
  have hw : M.factorization w < N.factorization w := by
    by_contra! hh
    have hd : N ∣ M := by
      apply (Nat.factorization_le_iff_dvd hn.ne' hm.ne').mp
      intro q
      by_cases hq : q = w
      · exact hq ▸ hh
      · exact (h q hq).le
    exact hl.not_ge (Nat.le_of_dvd hm hd)
  apply Nat.le_of_dvd hn
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos pw.pos hm).ne' hn.ne').mp
  intro q
  rw [Nat.factorization_mul pw.ne_zero hm.ne', Finsupp.add_apply]
  by_cases hq : q = w
  · subst q
    rw [pw.factorization_self]
    omega
  · rw [pw.factorization,h q hq]
    simp [hq]

theorem massLt :
    let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
    ∀ (F : ℕ → ℕ) (_hf : ∀ p ∈ Z, 0 < F p)
      (_hg : ∀ p ∈ Z, F p < G p) (_hw : w ∈ Z)
      {y : ℕ → ℕ} (_hy : 0 < y w),
    mass Z F y < mass Z G y := by
  intro mass F hf hg hw y hy
  apply Finset.prod_lt_prod (fun p h => pow_pos (hf p h) _)
    (fun p h => Nat.pow_le_pow_left (hg p h).le _)
  exact ⟨w,hw,Nat.pow_lt_pow_left (hg w hw) hy.ne'⟩

theorem massCross :
    let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
    ∀ (F : ℕ → ℕ) (_hg : ∀ p ∈ Z, F p ≤ G p)
      {y : ℕ → ℕ} {B : ℕ} (_hy : ∀ p, y p ≤ B),
    mass Z G y * (∏ p ∈ Z, F p)^B ≤
        mass Z F y * (∏ p ∈ Z, G p)^B := by
  intro mass F hg y B hy
  unfold mass
  rw [← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod' (fun p hp => ?_)
  have aux := Nat.pow_le_pow_left (hg p hp) (B-y p)
  calc
    _ = G p^(y p) * (F p^(y p) * F p^(B-y p)) := by
      rw [← pow_add,Nat.add_sub_of_le (hy p)]
    _ ≤ G p^(y p) * (F p^(y p) * G p^(B-y p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ aux)
    _ = _ := by
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (hy p)]

theorem paid :
    ∀ (_hp : ∀ p ∈ Z, Nat.Prime p) (_hw : w ∈ Z)
      (_pd : ∀ q ∈ Z, 0 < D q)
      (_hg : ∀ p ∈ Z, p^(D p) < G p)
      (_hd : (∏ p ∈ Z, G p) ∣ w * ∏ p ∈ Z, p^(D p)),
    let B := ∏ q ∈ Z.erase w, D q
    w * (∏ p ∈ Z, p^(D p))^B ≤ (∏ p ∈ Z, G p)^B := by
  intro hp hw pd hg hd
  let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
  intro B
  let F := fun p => p^(D p)
  let A := fun p q => (G p).factorization q
  have pf : ∀ p ∈ Z, 0 < F p := fun p h => pow_pos (hp p h).pos _
  have pg : ∀ p ∈ Z, 0 < G p := fun p h => (pf p h).trans (hg p h)
  have cap := valuationCap Z w D G hp hw pg hd
  obtain ⟨y,yw,yb,ye⟩ := payVector Z w D A
    (by
      intro q hq
      obtain ⟨hn,hi⟩ := mem_erase.mp hq
      simpa only [A,if_pos hi] using cap q hn)
    (fun q hq => pd q (mem_erase.mp hq).2)
  have bal : ∀ q, q ≠ w → (mass Z G y).factorization q =
      (mass Z F y).factorization q := by
    intro q hn
    unfold F
    rw [massVal Z G pg,massPrime Z D hp]
    by_cases hi : q ∈ Z
    · rw [if_pos hi]
      exact ye q (mem_erase.mpr ⟨hn,hi⟩)
    · rw [if_neg hi]
      have h0 : (∑ p ∈ Z, A p q) = 0 :=
        Nat.eq_zero_of_le_zero (by simpa only [A,if_neg hi] using cap q hn)
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ ∑ p ∈ Z, B * A p q :=
          sum_le_sum (fun p _ => Nat.mul_le_mul_right _ (yb p))
        _ = 0 := by rw [← mul_sum,h0,mul_zero]
  have hM := massPos Z pf y
  have hwle := onlySurplus w (hp w hw) hM (massLt Z w G F pf hg hw yw) bal
  apply le_of_mul_le_mul_left _ hM
  calc
    _ = w * mass Z F y * (∏ p ∈ Z, F p)^B := by unfold F; ring
    _ ≤ mass Z G y * (∏ p ∈ Z, F p)^B :=
      Nat.mul_le_mul_right _ hwle
    _ ≤ _ := massCross Z G F (fun p h => (hg p h).le) yb

end Records

theorem constrain :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : w ∈ Z) (_hp : ∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q)
      (_he : b*(∏ q ∈ Z, geom q (g q)) = w*(∏ q ∈ Z, q^(2*g q))),
    let B := ∏ q ∈ Z.erase w, 2*g q
    w*b^B ≤ w^B := by
  intro geom Z w b g hw hp he B
  let F := fun q => q^(2*g q)
  let G := fun q => geom q (g q)
  have pp := fun q (h : q ∈ Z) => (hp q h).1
  have hg : ∀ p ∈ Z, F p < G p :=
    fun p h => geom_large (pp p h).pos (hp p h).2.2
  have hd : (∏ p ∈ Z, G p) ∣ w * ∏ p ∈ Z, F p := by
    rw [← show b*(∏ p ∈ Z, G p) = w * ∏ p ∈ Z, F p from he]
    exact dvd_mul_left _ _
  have hh : w * (∏ p ∈ Z, F p)^B ≤ (∏ p ∈ Z, G p)^B :=
    paid Z w (fun p => 2*g p) G pp hw
      (fun p h => Nat.mul_pos (by decide) (hp p h).2.2) hg hd
  have pos : 0 < (∏ p ∈ Z, F p)^B :=
    pow_pos (prod_pos (fun p h => pow_pos (pp p h).pos _)) _
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = b^B*(w * (∏ p ∈ Z, F p)^B) := by ring
    _ ≤ b^B*(∏ p ∈ Z, G p)^B := Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [← mul_pow,← mul_pow]
      exact congrArg (fun n : ℕ => n^B) he

theorem telescope (k : ℕ) :
    (∏ i ∈ range k, (2*i+3))^2 ≤
      (2*k+1) * (∏ i ∈ range k, (2*i+2))^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,prod_range_succ,mul_pow,mul_pow]
    have hi : (2*k+1)*(2*k+3) ≤ (2*k+2)^2 := by nlinarith
    calc
      _ ≤ ((2*k+1)*(∏ i ∈ range k, (2*i+2))^2)*(2*k+3)^2 :=
        Nat.mul_le_mul_right _ ih
      _ = (2*k+3)*(∏ i ∈ range k, (2*i+2))^2*((2*k+1)*(2*k+3)) := by ring
      _ ≤ (2*k+3)*(∏ i ∈ range k, (2*i+2))^2*(2*k+2)^2 :=
        Nat.mul_le_mul_left _ hi
      _ = _ := by ring

theorem oddRatio (Z : Finset ℕ) (hp : ∀ q ∈ Z, q.Prime ∧ Odd q) :
    (∏ q ∈ Z, q)^2 ≤ (2*Z.card+1) * (∏ q ∈ Z, (q-1))^2 := by
  let f := fun i : ℕ => 2*i+3
  let T := (range Z.card).image f
  have inj : Set.InjOn f ↑(range Z.card) := by
    intro a _ b _ h
    dsimp [f] at h
    omega
  have ht : Z.card ≤ T.card := by
    unfold T
    rw [card_image_of_injOn inj,card_range]
  have ha : ∀ p ∈ Z, p ∉ T → ∀ q ∈ T, q ≤ p := by
    intro p h n q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi' := mem_range.mp hi
    obtain ⟨r,hr⟩ := (hp p h).2
    have h0 := (hp p h).1.one_lt
    by_contra! hlt
    apply n
    dsimp [f] at hlt
    exact mem_image.mpr ⟨r-1,mem_range.mpr (by omega),by dsimp [f];omega⟩
  have hmin : ∀ q ∈ T, 1 ≤ q := by
    intro q h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    dsimp [f]
    omega
  have le := swap_bound Z T ht ha hmin
  have num : (∏ q ∈ T, q) = ∏ i ∈ range Z.card, (2*i+3) := by
    unfold T
    rw [prod_image inj]
  have den : (∏ q ∈ T, (q-1)) = ∏ i ∈ range Z.card, (2*i+2) := by
    unfold T
    rw [prod_image inj]
    exact prod_congr rfl (fun i _ => by dsimp [f])
  rw [num,den] at le
  have pos : 0 < (∏ i ∈ range Z.card, (2*i+2))^2 :=
    pow_pos (prod_pos (fun _ _ => by omega)) _
  apply le_of_mul_le_mul_right _ pos
  have lt := Nat.pow_le_pow_left le 2
  rw [mul_pow,mul_pow] at lt
  exact lt.trans (by rw [mul_comm (2*Z.card+1),mul_assoc]; exact Nat.mul_le_mul_left _ (telescope _))

theorem uniform :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : w ∈ Z) (_hp : ∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q)
      (_hb : 0 < b)
      (_he : b*(∏ q ∈ Z, geom q (g q)) = w*(∏ q ∈ Z, q^(2*g q))),
    let B := ∏ q ∈ Z.erase w, 2*g q
    w^2 ≤ (2*Z.card+1)^B := by
  intro geom Z w b g hw hp hb he B
  have wp := (hp w hw).1.pos
  have hu : w*(∏ p ∈ Z, (p-1)) ≤ b*∏ p ∈ Z, p := by
    have hh := pressures g (S:=∅) (R:=Z) (by simp) (fun p h => (hp p h).1.one_lt)
      (fun p h => (hp p h).2.2) hb wp (by simpa [geom] using he)
    simpa using hh.1
  have hs := oddRatio Z fun q h => ⟨(hp q h).1,(hp q h).2.1⟩
  have hr : w^2 ≤ b^2*(2*Z.card+1) := by
    have hd : 0 < (∏ p ∈ Z, (p-1))^2 :=
      pow_pos (prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt)) _
    apply le_of_mul_le_mul_right _ hd
    have sq := Nat.pow_le_pow_left hu 2
    rw [mul_pow,mul_pow] at sq
    rw [mul_assoc (b^2)]
    exact sq.trans (Nat.mul_le_mul_left _ hs)
  have hq : w*b^B ≤ w^B := constrain g hw hp he
  apply le_of_mul_le_mul_right _ (show 0 < (b^B)^2 from pow_pos (pow_pos hb _) _)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left hq 2).trans
  rw [← pow_mul,mul_comm B, pow_mul,← pow_mul b,mul_comm B,pow_mul b,mul_comm _ ((b^2)^B),← mul_pow]
  exact Nat.pow_le_pow_left hr B

/- For p²+p+1 = w^e a short vector has norm w in the triangular lattice.
   Lifting it and comparing determinants gives the obstruction for e ≥ 2.
   The cube case uses Fermat instead. -/
section NormForm
theorem formPos :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    ∀ {a b : ℤ} (_ne : a ≠ 0 ∨ b ≠ 0),
    0 < form a b := by
  intro form a b ne
  unfold form
  have h : 0 < a^2+b^2 := by
    rcases ne with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]
  nlinarith [sq_nonneg (a+b)]

theorem mod4Form :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    ∀ {a b w : ℤ} (_h : form a b = 2*w),
    2 ∣ w := by
  intro form a b w h
  unfold form at h
  obtain ⟨u,hu⟩ : ∃ u : ℤ, a = 2*u ∨ a = 2*u+1 := ⟨a/2,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : ℤ, b = 2*v ∨ b = 2*v+1 := ⟨b/2,by omega⟩
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> ring_nf at h <;> omega

theorem shortVector :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    ∀ {p w : ℕ} (_hw : w.Prime) (_w3 : 3 < w)
      (_hd : w ∣ p^2+p+1),
    ∃ u v : ℤ, form u v = w ∧ (w : ℤ) ∣ u-(p:ℤ)*v := by
  intro form p w hw w3 hd
  let _ : Fact (Nat.Prime w) := ⟨hw⟩
  let m := Nat.sqrt w
  have mm : m*m < w := by
    refine lt_of_le_of_ne (Nat.sqrt_le w) ?_
    intro eq
    have wr : w ∣ m*m := eq.symm ▸ dvd_refl _
    have wm : w ∣ m := or_self_iff.mp (hw.dvd_mul.mp wr)
    have hm : m ≠ 0 := by intro e; rw [e,zero_mul] at eq;omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) wm
    nlinarith
  let f : Fin (m+1) × Fin (m+1) → ZMod w :=
    fun z => (z.1.val : ZMod w) - p * z.2.val
  have lt : Fintype.card (ZMod w) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin]
    exact Nat.lt_succ_sqrt w
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f lt
  let a := (i.val:ℤ)-k.val
  let b := (j.val:ℤ)-l.val
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    dsimp [a,b] at h
    exact ne (Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega)))
  have res : (w:ℤ) ∣ a-(p:ℤ)*b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp only [a,b]
    push_cast
    dsimp [f] at eq
    linear_combination eq
  have c : (w:ℤ) ∣ form a b := by
    have h1 : (w:ℤ) ∣ (p:ℤ)^2+p+1 := by exact_mod_cast hd
    have e : form a b = (a-p*b)*(a+(p+1)*b) + ((p:ℤ)^2+p+1)*b^2 :=
      by unfold form; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left res _) (dvd_mul_of_dvd_left h1 _)
  have h1 := formPos nz
  have h2 : form a b < 3*w := by
    have hm : (m:ℤ)*m < w := by exact_mod_cast mm
    have ha : -(m:ℤ) ≤ a ∧ a ≤ m := by dsimp [a]; omega
    have hb : -(m:ℤ) ≤ b ∧ b ≤ m := by dsimp [b]; omega
    have ha2 : a^2 ≤ (m:ℤ)^2 := by nlinarith
    have hb2 : b^2 ≤ (m:ℤ)^2 := by nlinarith
    unfold form
    nlinarith [sq_nonneg (a-b)]
  obtain ⟨d,he⟩ := c
  have dp : 0 < d := by nlinarith
  have dl : d < 3 := by nlinarith
  refine ⟨a,b,?_,res⟩
  rcases (show d = 1 ∨ d = 2 by omega) with e|e
  · simpa [e] using he
  · have e2 := mod4Form (a := a) (b := b) (w := (w:ℤ)) (by change form a b = _; rw [he,e,mul_comm])
    have od := hw.odd_of_ne_two (by omega)
    obtain ⟨z,hz⟩ := od
    omega

theorem patStep :
    let Patterns (u v a b : ℤ) (i : ℕ) : Prop :=
      v ∣ b ∧
      (i%3 = 0 → u ∣ b ∧ u+v ∣ b) ∧
      (i%3 = 1 → u ∣ a ∧ u+v ∣ a+b) ∧
      (i%3 = 2 → u ∣ a+b ∧ u+v ∣ a)
    ∀ {u v a b : ℤ} {i : ℕ} (_h : Patterns u v a b i),
    Patterns u v (u*a-v*b) (u*b+v*a+v*b) (i+1) := by
  intro Patterns u v a b i h
  obtain ⟨vb,h0,h1,h2⟩ := h
  have ab : u*a-v*b+(u*b+v*a+v*b) = (u+v)*a+u*b := by ring
  refine ⟨dvd_add (dvd_add (dvd_mul_of_dvd_right vb _) (dvd_mul_right _ _))
    (dvd_mul_right _ _),?_,?_,?_⟩
  · intro e
    obtain ⟨ua,sa⟩ := h2 (by omega)
    constructor
    · rw [show u*b+v*a+v*b = u*b+v*(a+b) by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ua _)
    · rw [show u*b+v*a+v*b = (u+v)*b+v*a by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right sa _)
  · intro e
    obtain ⟨ub,sb⟩ := h0 (by omega)
    rw [ab]
    exact ⟨dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ub _),
      dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right sb _)⟩
  · intro e
    obtain ⟨ua,sa⟩ := h1 (by omega)
    rw [ab]
    constructor
    · exact dvd_add (dvd_mul_of_dvd_right ua _) (dvd_mul_right _ _)
    · rw [show u*a-v*b = (u+v)*a-v*(a+b) by ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right sa _)

theorem represent :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    let Patterns (u v a b : ℤ) (i : ℕ) : Prop :=
      v ∣ b ∧
      (i%3 = 0 → u ∣ b ∧ u+v ∣ b) ∧
      (i%3 = 1 → u ∣ a ∧ u+v ∣ a+b) ∧
      (i%3 = 2 → u ∣ a+b ∧ u+v ∣ a)
    ∀ {u v p w : ℤ} {e : ℕ} (_form0 : form u v = w)
      (_start : w ∣ u-p*v) (_eq : w^e = p^2+p+1),
    ∀ i : ℕ, i ≤ e → ∃ a b : ℤ,
         form a b = w^i ∧ w^i ∣ a-p*b ∧ Patterns u v a b i := by
  intro form Patterns u v p w e form0 start eq i
  induction i with
  | zero =>
    intro _
    exact ⟨1,0,by simp [form],by simp,by simp [Patterns]⟩
  | succ i ih =>
    intro hi
    obtain ⟨a,b,f,d,h⟩ := ih (by omega)
    refine ⟨u*a-v*b,u*b+v*a+v*b,?_,?_,patStep h⟩
    · rw [pow_succ,← f,← form0]
      unfold form
      ring
    · have d2 : w^(i+1) ∣ p^2+p+1 := by rw [← eq]; exact pow_dvd_pow w hi
      rw [show u*a-v*b-p*(u*b+v*a+v*b) =
        (a-p*b)*(u-p*v)-(p^2+p+1)*(v*b) by ring]
      apply dvd_sub _ (dvd_mul_of_dvd_left d2 _)
      rw [pow_succ]
      exact mul_dvd_mul d start

theorem pairOne :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    let PairDiv (a b p : ℤ) : Prop :=
      (a ∣ p ∧ b ∣ p) ∨ (a ∣ p ∧ a+b ∣ p) ∨ (b ∣ p ∧ a+b ∣ p)
    ∀ {p a b : ℤ} (_h : form a b = p^2+p+1)
      (_e : a-p*b = p^2+p+1),
    PairDiv a b p := by
  intro form PairDiv p a b h e
  let M := p^2+p+1
  have mp : 0 < M := by dsimp [M]; nlinarith [sq_nonneg (2*p+1)]
  have eq : a = p*b+(p^2+p+1) := by linarith
  have pr : (b+p)*(b+p+1)*M = 0 := by
    rw [eq] at h
    unfold form at h
    dsimp [M]
    linear_combination h
  rcases mul_eq_zero.mp (mul_eq_zero.mp pr |>.resolve_right mp.ne') with s|s
  · have eb : b = -p := by linarith
    have es : a+b = 1 := by rw [eq,eb];ring
    exact .inr (.inr ⟨by simp [eb],by simp [es]⟩)
  · have eb : b = -p-1 := by linarith
    have ea : a = 1 := by rw [eq,eb];ring
    have es : a+b = -p := by rw [ea,eb];ring
    exact .inr (.inl ⟨by simp [ea],by simp [es]⟩)

theorem classify :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    let PairDiv (a b p : ℤ) : Prop :=
      (a ∣ p ∧ b ∣ p) ∨ (a ∣ p ∧ a+b ∣ p) ∨ (b ∣ p ∧ a+b ∣ p)
    ∀ {p a b : ℤ} (_h : form a b = p^2+p+1)
      (_hd : p^2+p+1 ∣ a-p*b),
    PairDiv a b p := by
  intro form PairDiv p a b h hd
  let M := p^2+p+1
  have mp : 0 < M := by dsimp [M];nlinarith [sq_nonneg (2*p+1)]
  have id1 : 3*(a-p*b)^2 + (a*(2*p+1)+b*(p+2))^2 = 4*M^2 := by
    dsimp [M]
    unfold form at h
    linear_combination 4*(p^2+p+1)*h
  obtain ⟨c,hc⟩ := hd
  change a-p*b = M*c at hc
  have cc : c^2 < 4 := by
    rw [hc,mul_pow] at id1
    by_contra! h4
    nlinarith only [id1,mul_le_mul_of_nonneg_left h4 (sq_nonneg M),
      sq_nonneg (a*(2*p+1)+b*(p+2)),sq_pos_of_pos mp]
  have small : -2 < c ∧ c < 2 := by constructor <;> nlinarith
  obtain ⟨lower,upper⟩ := small
  interval_cases c
  · have ht : form (-a) (-b) = p^2+p+1 := by
      unfold form at *
      linear_combination h
    have he : -a-p*(-b) = p^2+p+1 := by dsimp [M] at hc;linarith
    simpa only [PairDiv,← neg_add,neg_dvd] using pairOne ht he
  · have ab : a = p*b := by linarith
    have he : (b-1)*(b+1)*M = 0 := by
      rw [ab] at h
      unfold form at h
      dsimp [M]
      linear_combination h
    left
    rcases mul_eq_zero.mp (mul_eq_zero.mp he |>.resolve_right mp.ne') with e|e
    · simp [ab,show b = 1 by linarith]
    · simp [ab,show b = -1 by linarith]
  · exact pairOne h (by simpa [M] using hc)

theorem pairBase :
    let Patterns (u v a b : ℤ) (i : ℕ) : Prop :=
      v ∣ b ∧
      (i%3 = 0 → u ∣ b ∧ u+v ∣ b) ∧
      (i%3 = 1 → u ∣ a ∧ u+v ∣ a+b) ∧
      (i%3 = 2 → u ∣ a+b ∧ u+v ∣ a)
    let PairDiv (a b p : ℤ) : Prop :=
      (a ∣ p ∧ b ∣ p) ∨ (a ∣ p ∧ a+b ∣ p) ∨ (b ∣ p ∧ a+b ∣ p)
    ∀ {u v a b p : ℤ} {i : ℕ}
      (_h : Patterns u v a b i) (_hi : i%3 ≠ 0) (_c : PairDiv a b p),
    PairDiv u v p := by
  intro Patterns PairDiv u v a b p i h hi c
  obtain ⟨hv,_,h1,h2⟩ := h
  rcases (show i%3 = 1 ∨ i%3 = 2 by omega) with r|r
  · obtain ⟨x,z⟩ := h1 r
    rcases c with ⟨a1,b1⟩|⟨a1,c1⟩|⟨b1,c1⟩
    · exact .inl ⟨x.trans a1,hv.trans b1⟩
    · exact .inr (.inl ⟨x.trans a1,z.trans c1⟩)
    · exact .inr (.inr ⟨hv.trans b1,z.trans c1⟩)
  · obtain ⟨x,z⟩ := h2 r
    rcases c with ⟨a1,b1⟩|⟨a1,c1⟩|⟨b1,c1⟩
    · exact .inr (.inr ⟨hv.trans b1,z.trans a1⟩)
    · exact .inr (.inl ⟨x.trans c1,z.trans a1⟩)
    · exact .inl ⟨x.trans c1,hv.trans b1⟩

theorem pairImpossible :
    let form (a b : ℤ) : ℤ := a^2+a*b+b^2
    let PairDiv (a b p : ℤ) : Prop :=
      (a ∣ p ∧ b ∣ p) ∨ (a ∣ p ∧ a+b ∣ p) ∨ (b ∣ p ∧ a+b ∣ p)
    ∀ {p : ℕ} {u v : ℤ} (_hp : p.Prime)
      (_sm : form u v ≤ (p:ℤ)) (_lg : 3 < form u v)
      (_c : PairDiv u v p),
    False := by
  intro form PairDiv p u v hp sm lg c
  have hpp : 3 < (p:ℤ) := lg.trans_le sm
  have force (a : ℤ) (ha : a ∣ (p:ℤ)) (hb : 3*a^2 ≤ 4*form u v) : a^2 = 1 := by
    have hd : a.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr ha
    rcases hp.eq_one_or_self_of_dvd _ hd with h|h
    · rw [← Int.natAbs_sq,h]
      norm_num
    · rw [← Int.natAbs_sq,h] at hb
      nlinarith
  have h1 : u ∣ (p:ℤ) → u^2 = 1 := fun h => force u h
    (by unfold form;nlinarith [sq_nonneg (u+2*v)])
  have h2 : v ∣ (p:ℤ) → v^2 = 1 := fun h => force v h
    (by unfold form;nlinarith [sq_nonneg (2*u+v)])
  have h3 : u+v ∣ (p:ℤ) → (u+v)^2 = 1 := fun h => force (u+v) h
    (by unfold form;nlinarith [sq_nonneg (u-v)])
  unfold form at lg
  rcases c with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · nlinarith [h1 a,h2 b,sq_nonneg (u-v)]
  · nlinarith [h1 a,h3 b,sq_nonneg (2*u+v)]
  · nlinarith [h2 a,h3 b,sq_nonneg (u+2*v)]

theorem cubeImpossible {p w n : ℕ} (hp : p.Prime) (pw : w.Prime)
    (hw : 3 < w) (he : 0 < n) (eq : w^(3*n) = p^2+p+1) : False := by
  let x := w^n
  have eq' : x^3 = p^2+p+1 := by
    dsimp [x]
    rw [← pow_mul,mul_comm n,eq]
  have xl : 3 < x := hw.trans_le (Nat.le_self_pow he.ne' w)
  have xp : x < p := by
    have p2 := hp.two_le
    by_contra! ht
    have hi := Nat.pow_le_pow_left ht 2
    nlinarith [Nat.mul_le_mul_left (x^2) (show 4 ≤ x by omega)]
  have pn : p%3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have p1 : p%3 ≠ 1 := by
    intro h
    have h3 : 3 ∣ p^2+p+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.add_mod (p^2) p 3,Nat.pow_mod,h]
    rw [← eq] at h3
    have := pw.eq_one_or_self_of_dvd 3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have xn : (x : ZMod p) ≠ 0 := fun h =>
    xp.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x p).mp h))
  have eq3 : (x : ZMod p)^3 = 1 := by
    rw [← Nat.cast_pow,eq']
    push_cast
    simp
  have he1 : p-1 = 3*(p/3)+1 := by omega
  have hfer := ZMod.pow_card_sub_one_eq_one xn
  rw [he1,pow_succ,pow_mul,eq3,one_pow,one_mul] at hfer
  have zd : ((x-1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x),hfer,Nat.cast_one,sub_self]
  have := Nat.le_of_dvd (show 0 < x-1 by omega)
    ((ZMod.natCast_eq_zero_iff (x-1) p).mp zd)
  omega

theorem purePrime {p w e : ℕ} (hp : p.Prime) (pw : w.Prime)
    (hw : 3 < w) (h : p^2+p+1 = w^e) : e = 1 := by
  by_contra he
  have p2 := hp.two_le
  have en : 0 < e := by
    by_contra! ht
    rw [show e = 0 by omega,pow_zero] at h
    nlinarith
  have wp : w ≤ p := by
    have le := Nat.pow_le_pow_right pw.pos (show 2 ≤ e by omega)
    nlinarith
  have ne : e%3 ≠ 0 := by
    intro hh
    obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero hh
    exact cubeImpossible hp pw hw (by omega) h.symm
  obtain ⟨u,v,f,hd⟩ := shortVector (p:=p) pw hw
    (by rw [h];exact dvd_pow_self _ en.ne')
  have eq : (w:ℤ)^e = (p:ℤ)^2+p+1 := by exact_mod_cast h.symm
  obtain ⟨a,b,fa,aa,hpat⟩ := represent f hd eq e le_rfl
  rw [eq] at fa aa
  exact pairImpossible hp (by rw [f];omega) (by rw [f];omega)
    (pairBase hpat ne (classify fa aa))

end NormForm
/- Charge a prime occurring once to a prime dividing p²+p+1 away from w.
   The pure power lemma leaves at most one exception. The valuation at 3
   bounds how many primes can receive these charges. -/
section CardBound
theorem congruence3 {p q : ℕ} (hq : q.Prime) (hd : q ∣ p^2+p+1) :
    q = 3 ∨ q%3 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h : (p:ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (p^2+p+1) q).mpr hd
  have h3 : (p:ZMod q)^3 = 1 := by
    linear_combination ((p:ZMod q)-1)*h
  by_cases hp : (p:ZMod q) = 1
  · left
    rw [hp] at h
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_num;linear_combination h)
    exact ((Nat.prime_three.eq_one_or_self_of_dvd _ hq3).resolve_left hq.ne_one)
  have np : (p:ZMod q) ≠ 0 := by
    intro he
    rw [he] at h
    simp at h
  have ord := ZMod.pow_card_sub_one_eq_one np
  have od : orderOf (p:ZMod q) = 3 := by
    have ne : orderOf (p:ZMod q) ≠ 1 := by
      intro he
      have he1 := pow_orderOf_eq_one (p:ZMod q)
      rw [he,pow_one] at he1
      exact hp he1
    exact (Nat.prime_three.eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one h3)).resolve_left ne
  have hq3 := orderOf_dvd_of_pow_eq_one ord
  rw [od] at hq3
  have := hq.two_le
  right
  omega

theorem atMostOne (T : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) (w : ℕ) :
    (∑ p ∈ T, if f p = w then 1 else 0) ≤ 1 := by
  rw [← sum_filter]
  have hc : (T.filter (fun p => f p = w)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hf ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simpa using hc

theorem uniqueSimple (T : Finset ℕ) (w : ℕ) :
    (∑ p ∈ T, if p^2+p+1 = w then 1 else 0) ≤ 1 := by
  apply atMostOne T (fun p => p^2+p+1) _ w
  intro a b h
  dsimp at h
  nlinarith
variable (Z : Finset ℕ) (w : ℕ) (g G : ℕ → ℕ)
theorem defectMono :
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {T : Finset ℕ} (_ht : T ⊆ Z.erase w),
    (∑ p ∈ T, (g p - 1)) ≤ defect Z w g := by
  intro defect T ht
  exact sum_le_sum_of_subset ht

theorem defectAt :
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {q : ℕ} (_hq : q ∈ Z.erase w),
    g q ≤ 1 + defect Z w g := by
  intro defect q hq
  have h : g q - 1 ≤ defect Z w g :=
    single_le_sum (f:=fun p => g p-1) (fun _ _ => Nat.zero_le _) hq
  omega

theorem receiverBound :
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    let receivers (Z : Finset ℕ) (w : ℕ) : Finset ℕ := (Z.erase w).filter (fun q => q = 3 ∨ q%3 = 1)
    ∀ (_hw : 3 < w)
      (_hp : ∀ p ∈ Z, 0 < g p ∧ 0 < G p ∧ (g p = 1 → G p = p^2+p+1))
      (_cap : ∀ q, q ≠ w → (∑ p ∈ Z, (G p).factorization q) ≤
        if q ∈ Z then 2*g q else 0),
    (receivers Z w).card ≤ 3 + 3*defect Z w g := by
  intro defect receivers hw hp cap
  let V := receivers Z w
  have sub : V ⊆ Z.erase w := filter_subset _ _
  have sub' := sub.trans (erase_subset _ _)
  have le : (∑ p ∈ V, (G p).factorization 3) ≤ 2+2*defect Z w g := by
    apply le_trans (sum_le_sum_of_subset sub')
    apply (cap 3 hw.ne).trans
    by_cases h : 3 ∈ Z
    · rw [if_pos h]
      have : g 3 ≤ 1 + defect Z w g := defectAt Z w g (mem_erase.mpr ⟨hw.ne,h⟩)
      omega
    · simp [h]
  have k : (∑ _ ∈ V, (1:ℕ)) ≤ ∑ p ∈ V,
      ((if p = 3 then 1 else 0) + (g p-1) + (G p).factorization 3) := by
    apply sum_le_sum
    intro p h
    by_cases h3 : p = 3
    · rw [if_pos h3]; omega
    have r := (mem_filter.mp h).2.resolve_left h3
    obtain ⟨gp,pg,s⟩ := hp p (sub' h)
    by_cases eg : g p = 1
    · have d : 3 ∣ G p := by
        rw [s eg]
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,Nat.add_mod (p^2) p 3,Nat.pow_mod,r]
      have hi := Nat.prime_three.factorization_pos_of_dvd pg.ne' d
      omega
    · omega
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at k
  have first : (∑ p ∈ V, if p = 3 then 1 else 0) ≤ 1 :=
    atMostOne V id Function.injective_id 3
  have second : (∑ p ∈ V, (g p-1)) ≤ defect Z w g := defectMono Z w g sub
  change V.card ≤ _
  omega

theorem charge :
    let receivers (Z : Finset ℕ) (w : ℕ) : Finset ℕ := (Z.erase w).filter (fun q => q = 3 ∨ q%3 = 1)
    ∀ (_hw : 3 < w) (_pw : w.Prime)
      (_hp : ∀ p ∈ Z, p.Prime ∧ 0 < g p ∧ 0 < G p ∧ (g p = 1 → G p = p^2+p+1))
      (_cap : ∀ q, q ≠ w → (∑ p ∈ Z, (G p).factorization q) ≤
        if q ∈ Z then 2*g q else 0)
      (p : ℕ) (_ph : p ∈ Z),
    1 ≤ (if p^2+p+1 = w then 1 else 0) + (g p-1) +
        ∑ q ∈ receivers Z w, (G p).factorization q := by
  intro receivers hw pw hp cap p ph
  obtain ⟨pr,gp,pg,s⟩ := hp p ph
  by_cases gg : g p = 1
  · by_cases u : p^2+p+1 = w
    · rw [if_pos u]; omega
    have hx : ∃ q : ℕ, q.Prime ∧ q ∣ G p ∧ q ≠ w := by
      by_contra! h
      have he := Nat.eq_prime_pow_of_unique_prime_dvd (p:=w) pg.ne'
        (fun {q} hq hd => h q hq hd)
      rw [s gg] at he
      rw [purePrime pr pw hw he,pow_one] at he
      exact u he
    obtain ⟨q,hq,dq,ne⟩ := hx
    have v := hq.factorization_pos_of_dvd pg.ne' dq
    have qZ : q ∈ Z := by
      by_contra hn
      have t := cap q ne
      rw [if_neg hn] at t
      exact v.not_ge ((single_le_sum (f:=fun p => (G p).factorization q)
        (fun _ _ => Nat.zero_le _) ph).trans t)
    have hh : q ∈ receivers Z w := mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne,qZ⟩,congruence3 hq (by rwa [← s gg])⟩
    have vq := single_le_sum (f:=fun q => (G p).factorization q)
      (fun _ _ => Nat.zero_le _) hh
    omega
  · omega

theorem sizeEstimate :
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ (_hw : 3 < w) (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ 0 < g p ∧ 0 < G p ∧ (g p = 1 → G p = p^2+p+1))
      (_cap : ∀ q, q ≠ w → (∑ p ∈ Z, (G p).factorization q) ≤
        if q ∈ Z then 2*g q else 0),
    Z.card ≤ 8 + 9*defect Z w g := by
  intro defect hw hz hp cap
  let receivers (Z : Finset ℕ) (w : ℕ) : Finset ℕ := (Z.erase w).filter (fun q => q = 3 ∨ q%3 = 1)
  let U := Z.erase w
  let V := receivers Z w
  have sub : V ⊆ Z.erase w := filter_subset _ _
  have rc : V.card ≤ 3 + 3*defect Z w g :=
    receiverBound Z w g G hw (fun p h => (hp p h).2) cap
  have c : (∑ _ ∈ U, (1:ℕ)) ≤ ∑ p ∈ U,
      ((if p^2+p+1 = w then 1 else 0)+(g p-1)+∑ q ∈ V, (G p).factorization q) :=
    sum_le_sum (fun p h =>
      charge Z w g G hw (hp w hz).1 hp cap p (mem_erase.mp h).2)
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,
    sum_comm (s:=U) (t:=V)] at c
  have rc2 : (∑ q ∈ V, ∑ p ∈ U, (G p).factorization q) ≤
      2*V.card + 2*defect Z w g := by
    calc
      _ ≤ ∑ q ∈ V, (2 + 2*(g q-1)) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨ne,hi⟩ := mem_erase.mp (sub hq)
        have b := cap q ne
        rw [if_pos hi] at b
        exact (sum_le_sum_of_subset (erase_subset w Z)).trans (b.trans (by omega))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm V.card,← mul_sum]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (defectMono Z w g sub)) _
  have pure := uniqueSimple U w
  have sz : U.card+1 = Z.card := card_erase_add_one hz
  have defeq : (∑ p ∈ U, (g p-1)) = defect Z w g := rfl
  omega

end CardBound
/- The case E = 0. Follow 3, 13, 61, 97 and bound the odd denominator. -/
section BaseCase

theorem triple :
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} {w a b c : ℕ} (_h : (redSet Z w).card ≤ 2)
      (_ha : a ∈ Z) (_hb : b ∈ Z) (_hc : c ∈ Z)
      (_h1 : a ≠ w) (_h2 : b ≠ w) (_h3 : c ≠ w)
      (_qa : a%3 = 1) (_qb : b%3 = 1) (_qc : c%3 = 1)
      (_hh : ({a,b,c} : Finset ℕ).card = 3),
    False := by
  intro redSet Z w a b c h ha hb hc h1 h2 h3 qa qb qc hh
  have hs : ({a,b,c} : Finset ℕ) ⊆ redSet Z w := by
    simp [insert_subset_iff,singleton_subset_iff,redSet,h1,h2,h3,qa,qb,qc,ha,hb,hc]
  have := card_le_card hs
  omega

theorem forceW :
    let closeSimple (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} {w : ℕ} (_hw : 3 < w) (_h : 3 ∈ Z)
      (_c : closeSimple Z w) (_rc : (redSet Z w).card ≤ 2),
    w = 13 ∨ w = 61 ∨ w = 97 := by
  intro closeSimple redSet Z w hw h c rc
  have a := c 3 h hw.ne 13 (by norm_num) (by decide)
  by_cases x : 13 = w
  · exact .inl x.symm
  have b := c 13 a x 61 (by norm_num) (by decide)
  by_cases y : 61 = w
  · exact .inr (.inl y.symm)
  have d := c 61 b y 97 (by norm_num) (by decide)
  by_contra! hh
  exact triple rc a b d x y hh.2.2.symm (by decide) (by decide) (by decide) (by decide)

theorem forbidden :
    let closeSimple (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} {w : ℕ}
      (_hw : w = 13 ∨ w = 61 ∨ w = 97)
      (_c : closeSimple Z w) (_rc : (redSet Z w).card ≤ 2),
    ∀ p ∈ ({5,7,11,31,37,47,53,59} : Finset ℕ), p ∉ Z := by
  intro closeSimple redSet Z w hw c rc
  have no7 : 7 ∉ Z := by
    intro a
    have b := c 7 a (by omega) 19 (by norm_num) (by decide)
    have d := c 19 b (by omega) 127 (by norm_num) (by decide)
    exact triple rc a b d (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
  have no31 : 31 ∉ Z := by
    intro a
    have b := c 31 a (by omega) 331 (by norm_num) (by decide)
    exact no7 (c 331 b (by omega) 7 (by norm_num) (by decide))
  have no37 : 37 ∉ Z := by
    intro a
    exact no7 (c 37 a (by omega) 7 (by norm_num) (by decide))
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun a => no31 (c 5 a (by omega) 31 (by norm_num) (by decide))
  · exact no7
  · exact fun a => no7 (c 11 a (by omega) 7 (by norm_num) (by decide))
  · exact no31
  · exact no37
  · exact fun a => no37 (c 47 a (by omega) 37 (by norm_num) (by decide))
  · exact fun a => no7 (c 53 a (by omega) 7 (by norm_num) (by decide))
  · intro a
    have b := c 59 a (by omega) 3541 (by norm_num) (by decide)
    exact no37 (c 3541 b (by omega) 37 (by norm_num) (by decide))

theorem special97 :
    let closeSimple (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} (_h : 3 ∈ Z) (_c : closeSimple Z 97)
      (_rc : (redSet Z 97).card ≤ 2),
    17 ∉ Z ∧ 19 ∉ Z := by
  intro closeSimple redSet Z h c rc
  have a := c 3 h (by decide) 13 (by norm_num) (by decide)
  have b := c 13 a (by decide) 61 (by norm_num) (by decide)
  constructor
  · intro hs
    have d := c 17 hs (by decide) 307 (by norm_num) (by decide)
    exact triple rc a b d (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · intro hs
    exact triple rc a b hs (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

theorem smallOdds {Z : Finset ℕ} {w b : ℕ} (cw : w = 13 ∨ w = 61 ∨ w = 97)
    (hh : 3 ∈ Z) (hz : w ∈ Z) (bo : Odd b)
    (a : 13 ∈ Z) (if97 : w = 97 → 61 ∈ Z ∧ 17 ∉ Z ∧ 19 ∉ Z)
    (ff : ∀ p ∈ ({5,7,11,31,37,47,53,59} : Finset ℕ), p ∉ Z)
    (mb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ Z)
    (up : 10*w ≤ 21*b)
    (lo : ∀ T : Finset ℕ, T ⊆ Z →
      b*(∏ p ∈ T, (p^2+p+1)) ≤ w*∏ p ∈ T, p^2) : False := by
  have no (p) (h : p ∈ ({5,7,11,31,37,47,53,59} : Finset ℕ)) (hp : Nat.Prime p) :
      ¬ p ∣ b := fun d => ff p h (mb p hp d)
  obtain ⟨z,he⟩ := bo
  rcases cw with rfl|rfl|rfl
  · have h := lo {3,13} (by simp [insert_subset_iff,singleton_subset_iff,hh,hz])
    norm_num [prod_insert] at h
    exact no 7 (by decide) (by decide) (by omega)
  · have h := lo {3,13,61} (by simp [insert_subset_iff,singleton_subset_iff,hh,hz,a])
    norm_num [prod_insert] at h
    have n1 := no 31 (by decide) (by decide)
    have n2 := no 11 (by decide) (by decide)
    have n3 := no 5 (by decide) (by decide)
    have n4 := no 37 (by decide) (by decide)
    have cases : b = 31 ∨ b = 33 ∨ b = 35 ∨ b = 37 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨d,r1,r2⟩ := if97 rfl
    have h := lo {3,13,61,97} (by simp [insert_subset_iff,singleton_subset_iff,hh,hz,a,d])
    norm_num [prod_insert] at h
    have n1 := no 47 (by decide) (by decide)
    have n2 := no 7 (by decide) (by decide)
    have n3 : ¬17 ∣ b := fun v => r1 (mb 17 (by norm_num) v)
    have n4 := no 53 (by decide) (by decide)
    have n5 := no 5 (by decide) (by decide)
    have n6 : ¬19 ∣ b := fun v => r2 (mb 19 (by norm_num) v)
    have n7 := no 59 (by decide) (by decide)
    have cases : b = 47 ∨ b = 49 ∨ b = 51 ∨ b = 53 ∨ b = 55 ∨ b = 57 ∨ b = 59 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem emptyTable :
    let closeSimple (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} {w b : ℕ} (_hw : 3 < w)
      (_hh : 3 ∈ Z) (_hz : w ∈ Z) (_bo : Odd b)
      (_c : closeSimple Z w) (_rc : (redSet Z w).card ≤ 2)
      (_mb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ Z)
      (_up : 10*w ≤ 21*b)
      (_lo : ∀ T : Finset ℕ, T ⊆ Z →
        b*(∏ p ∈ T, (p^2+p+1)) ≤ w*∏ p ∈ T, p^2),
    False := by
  intro closeSimple redSet Z w b hw hh hz bo c rc mb up lo
  have cw := forceW hw hh c rc
  have ff := forbidden cw c rc
  have a := c 3 hh hw.ne 13 (by norm_num) (by decide)
  refine smallOdds cw hh hz bo a ?_ ff mb up lo
  rintro rfl
  exact ⟨c 13 a (by decide) 61 (by norm_num) (by decide),special97 hh c rc⟩

theorem divThreeGeom {p : ℕ} (h : p%3 = 1) : 3 ∣ p^2+p+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.add_mod (p^2) p 3,Nat.pow_mod,h]

theorem noRedGap :
    let redSet (Z : Finset ℕ) (w : ℕ) :=
      (Z.erase w).filter (fun q => q%3 = 1)
    ∀ {Z : Finset ℕ} {w : ℕ} {G : ℕ → ℕ} 
      (_hp : ∀ p ∈ Z, p ≠ w → G p = p^2+p+1)
      (_cap3 : (∑ p ∈ Z, (G p).factorization 3) ≤ 2),
    (redSet Z w).card ≤ 2 := by
  intro redSet Z w G hp cap3
  let T := redSet Z w
  have ss : T ⊆ Z := (filter_subset _ _).trans (erase_subset _ _)
  have t : (∑ _ ∈ T, (1:ℕ)) ≤ ∑ p ∈ T, (G p).factorization 3 := by
    apply sum_le_sum
    intro p h
    obtain ⟨u,h3⟩ := mem_filter.mp h
    obtain ⟨v,hi⟩ := mem_erase.mp u
    rw [hp p hi v]
    exact Nat.prime_three.factorization_pos_of_dvd (by positivity) (divThreeGeom h3)
  rw [sum_const,smul_eq_mul,mul_one] at t
  exact t.trans ((sum_le_sum_of_subset ss).trans cap3)

theorem shortUpper (Z : Finset ℕ) {w b : ℕ} (hz : Z.card ≤ 8)
    (hp : ∀ p ∈ Z, p.Prime ∧ Odd p)
    (bad : ∀ p ∈ ({5,7,11,31,37,47,53,59} : Finset ℕ), p ∉ Z)
    (ub : w*(∏ p ∈ Z, (p-1)) ≤ b*∏ p ∈ Z, p) :
    10*w ≤ 21*b := by
  let T : Finset ℕ := {3,13,17,19,23,29,31,37}
  have ct : T.card = 8 := by decide
  have mon : ∀ p ∈ Z, p ∉ T → ∀ q ∈ T, q ≤ p := by
    intro p hm pn q hq
    have ubq : q ≤ 37 := by simp [T] at hq; omega
    by_cases big : 37 ≤ p
    · exact ubq.trans big
    have hsmall : ∀ a ∈ range 37, Nat.Prime a → Odd a → a ∈ T ∨
        a ∈ ({5,7,11,31,37,47,53,59} : Finset ℕ) := by decide
    exact False.elim (bad p ((hsmall p (mem_range.mpr (by omega))
      (hp p hm).1 (hp p hm).2).resolve_left pn) hm)
  have hi := swap_bound Z T (hz.trans_eq ct.symm) mon (by decide)
  have hn : (∏ p ∈ T, p) = 9637322253 := by decide
  have hd : (∏ p ∈ T, (p-1)) = 4598415360 := by decide
  rw [hn,hd] at hi
  have pd : 0 < ∏ p ∈ Z, (p-1) :=
    prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt)
  apply le_of_mul_le_mul_right _ pd
  nlinarith only [Nat.mul_le_mul_right 4598415360 ub,Nat.mul_le_mul_left b hi,
    Nat.zero_le (b * (∏ p ∈ Z, (p-1)))]

theorem needThree :
    let closeSimple (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
    ∀ {Z : Finset ℕ} {w : ℕ} {G : ℕ → ℕ}
      (_pw : w.Prime) (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, p ≠ w → G p = p^2+p+1)
      (_c : closeSimple Z w)
      (_ch : ∀ p ∈ Z.erase w, 1 ≤ (if p^2+p+1 = w then 1 else 0) +
         ∑ q ∈ (Z.erase w).filter (fun r => r = 3 ∨ r%3 = 1), (G p).factorization q)
      (_full : 2 ≤ (∑ p ∈ Z, (G p).factorization w))
      (_wm : ¬ w ∣ G w),
    3 ∈ Z := by
  intro closeSimple Z w G pw hz hp c ch full wm
  by_contra hn
  have e : (Z.erase w).filter (fun r => r = 3 ∨ r%3 = 1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨ht,r⟩ := mem_filter.mp h
    obtain ⟨ne,m⟩ := mem_erase.mp ht
    rcases r with rfl|r
    · exact hn m
    · exact hn (c _ m ne 3 Nat.prime_three (divThreeGeom r))
  have heq : (∑ p ∈ Z.erase w, (G p).factorization w) =
      ∑ p ∈ Z.erase w, if p^2+p+1 = w then 1 else 0 := by
    apply sum_congr rfl
    intro p h
    have t := ch p h
    rw [e,sum_empty,add_zero] at t
    have f : p^2+p+1 = w := by
      by_contra a
      rw [if_neg a] at t
      omega
    obtain ⟨ne,hp'⟩ := mem_erase.mp h
    rw [hp p hp' ne,if_pos f,f,pw.factorization_self]
  rw [← Z.add_sum_erase (fun q => (G q).factorization w) hz,
    Nat.factorization_eq_zero_of_not_dvd wm,zero_add,heq] at full
  exact (by decide : ¬ (2:ℕ) ≤ 1) (full.trans (uniqueSimple (Z.erase w) w))

theorem geomNondiv :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {w : ℕ} (_pw : w.Prime) (n : ℕ),
    ¬ w ∣ geom w n := by
  intro geom w pw n hd
  have hz := (ZMod.natCast_eq_zero_iff _ w).mpr hd
  let _ : Fact w.Prime := ⟨pw⟩
  unfold geom at hz
  rw [sum_range_succ'] at hz
  push_cast at hz
  simp at hz

theorem fullW :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : w ∈ Z) (_hp : ∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b*(∏ q ∈ Z, geom q (g q)) = w*(∏ q ∈ Z, q^(2*g q))),
    2 ≤ ∑ q ∈ Z, (geom q (g q)).factorization w := by
  intro geom Z w b g hw hp hb bl he
  have pw := (hp w hw).1
  have hg : ∀ q ∈ Z, geom q (g q) ≠ 0 :=
    fun q h => (Nat.lt_trans (pow_pos (hp q h).1.pos _)
      (geom_large (hp q h).1.pos (hp q h).2.2)).ne'
  have hn := prod_ne_zero_iff.mpr hg
  have hw2 : w^2 ∣ ∏ q ∈ Z, q^(2*g q) := by
    have h := (hp w hw).2.2
    exact dvd_trans (pow_dvd_pow w (show 2 ≤ 2*g w by omega))
      (dvd_prod_of_mem _ hw)
  have hd : w^2 ∣ b*(∏ q ∈ Z, geom q (g q)) := by
    rw [he]; exact dvd_mul_of_dvd_right hw2 _
  have cop : w.Coprime b :=
    pw.coprime_iff_not_dvd.mpr (fun h => bl.not_ge (Nat.le_of_dvd hb h))
  have d := (cop.pow_left 2).dvd_of_dvd_mul_left hd
  rw [← Nat.factorization_prod_apply hg]
  exact (pw.pow_dvd_iff_le_factorization hn).mp d

end BaseCase

theorem extent :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w) (_ho : Odd b)
      (_he : b*(∏ q ∈ Z, geom q (g q)) = w*(∏ q ∈ Z, q^(2*g q))),
    1 ≤ defect Z w g ∧ Z.card ≤ 8+9*defect Z w g := by
  intro geom defect Z w b g hw hz hp hb bl ho he
  let receivers (Z : Finset ℕ) (w : ℕ) : Finset ℕ := (Z.erase w).filter (fun q => q = 3 ∨ q%3 = 1)
  let closeSimple (Z : Finset ℕ) (w : ℕ) :=
    ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
  let redSet (Z : Finset ℕ) (w : ℕ) :=
    (Z.erase w).filter (fun q => q%3 = 1)
  let G := fun p => geom p (g p)
  have hw' := (hp w hz).1
  have pz : ∀ p ∈ Z, p.Prime ∧ 0 < g p ∧ 0 < G p ∧
      (g p = 1 → G p = p^2+p+1) := by
    intro p h
    obtain ⟨pr,_,gp⟩ := hp p h
    refine ⟨pr,gp,(pow_pos pr.pos _).trans (geom_large pr.pos gp),?_⟩
    intro eg
    dsimp only [G,geom]
    rw [eg]
    norm_num [sum_range_succ]
    ring
  have hd : (∏ p ∈ Z, G p) ∣ w * ∏ p ∈ Z, p^(2*g p) := by
    rw [← he]
    exact dvd_mul_left _ _
  have cap := valuationCap Z w (fun p => 2*g p) G
    (fun p h => (hp p h).1) hz (fun p h => (pz p h).2.2.1) hd
  have bound : Z.card ≤ 8+9*defect Z w g := sizeEstimate Z w g G hw hz pz cap
  refine ⟨?_,bound⟩
  by_contra! neg
  have sz : Z.card ≤ 8 := by omega
  have one : ∀ p ∈ Z, p ≠ w → g p = 1 := by
    intro p h ne
    have : g p ≤ 1 + defect Z w g := defectAt Z w g (mem_erase.mpr ⟨ne,h⟩)
    have := (hp p h).2.2
    omega
  have es : ∀ p ∈ Z, p ≠ w → G p = p^2+p+1 :=
    fun p h ne => (pz p h).2.2.2 (one p h ne)
  have cl : closeSimple Z w := by
    intro p h ne q pr dq
    by_contra nq
    have nw : q ≠ w := by rintro rfl; exact nq hz
    have off := cap q nw
    rw [if_neg nq] at off
    have hpos := pr.factorization_pos_of_dvd (pz p h).2.2.1.ne'
      (show q ∣ G p by rw [es p h ne]; exact dq)
    exact hpos.not_ge ((single_le_sum (f:=fun p => (G p).factorization q)
      (fun _ _ => Nat.zero_le _) h).trans off)
  have h3 : 3 ∈ Z := by
    refine needThree hw' hz es cl ?_ (fullW g hz hp hb bl he) (geomNondiv hw' (g w))
    intro p h
    obtain ⟨ne,hp'⟩ := mem_erase.mp h
    simpa only [receivers,one p hp' ne,Nat.sub_self,add_zero] using
      charge Z w g G hw hw' pz cap p hp'
  have rc : (redSet Z w).card ≤ 2 := by
    apply noRedGap es
    simpa only [if_pos h3,one 3 h3 hw.ne,mul_one] using cap 3 hw.ne
  have cost : ∀ T : Finset ℕ, T ⊆ Z →
      b*(∏ p ∈ T, (p^2+p+1)) ≤ w*∏ p ∈ T, p^2 :=
    fun T h => min_cost h g (fun p x => ⟨(hp p x).1.pos,(hp p x).2.2⟩) he
  have mb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ Z := fun q h d =>
    mandatory hz g (fun p x => (hp p x).1) he
      (Nat.mem_primeFactors.mpr ⟨h,dvd_mul_of_dvd_left d _,(Nat.mul_pos hb hw'.pos).ne'⟩)
  apply emptyTable hw h3 hz ho cl rc mb _ cost
  have hq := pressures g (S:=∅) (R:=Z) (by simp) (fun p h => (hp p h).1.one_lt)
    (fun p h => (hp p h).2.2) hb hw'.pos (by simpa [geom] using he)
  apply shortUpper Z sz (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
    (forbidden (forceW hw h3 cl rc) cl rc)
  simpa using hq.1

section Records
variable (Z : Finset ℕ) (w : ℕ) (D : ℕ → ℕ) (A : ℕ → ℕ → ℕ)

theorem viaBound :
    let via (T : Finset ℕ) (A : ℕ → ℕ → ℕ) (i j : ℕ) :=
      2*A i j + ∑ r ∈ T, A i r * A r j
    ∀ (H T : Finset ℕ)
      (_hc : ∀ j ∈ H.erase w, (∑ i ∈ H, A i j) + (∑ r ∈ T, A r j) ≤ D j)
      (_ht : ∀ r ∈ T, (∑ i ∈ H, A i r) ≤ 2)
      (j : ℕ) (_hj : j ∈ H.erase w),
    (∑ i ∈ H, via T A i j) ≤ 2*D j := by
  intro via H T hc ht j hj
  unfold via
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=H) (t:=T)]
  have le : (∑ r ∈ T, ∑ i ∈ H, A i r * A r j) ≤ 2 * ∑ r ∈ T, A r j := by
    rw [mul_sum]
    refine sum_le_sum (fun r h => ?_)
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (ht r h)
  have := hc j hj
  omega

theorem viaIn :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    let via (T : Finset ℕ) (A : ℕ → ℕ → ℕ) (i j : ℕ) :=
      2*A i j + ∑ r ∈ T, A i r * A r j
    ∀ (H T : Finset ℕ) (x : ℕ → ℕ) (j : ℕ),
    incoming H (via T A) x j =
      (∑ i ∈ H, 2*x i * A i j) + ∑ r ∈ T, incoming H A x r * A r j := by
  intro incoming via H T x j
  unfold incoming via
  simp only [mul_add,sum_add_distrib,mul_sum,sum_mul]
  rw [sum_comm (s:=H) (t:=T)]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem compressed :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    ∀ (H T : Finset ℕ) (_hw : w ∈ H) (_dt : Disjoint H T)
      (_hc : ∀ j ∈ (H ∪ T).erase w, (∑ i ∈ H ∪ T, A i j) ≤ D j)
      (_pos : ∀ j ∈ H, 0 < D j)
      (_ht : ∀ r ∈ T, D r = 2)
      (_h0 : ∀ r ∈ T, ∀ t ∈ T, A r t = 0),
    ∃ y : ℕ → ℕ, 0 < y w ∧
        (∀ p, y p ≤ 2 * ∏ q ∈ H.erase w, 2*D q) ∧
        ∀ q ∈ (H ∪ T).erase w, incoming (H ∪ T) A y q = D q * y q := by
  intro incoming H T hw dt hc pos ht h0
  let via (T : Finset ℕ) (A : ℕ → ℕ → ℕ) (i j : ℕ) :=
    2*A i j + ∑ r ∈ T, A i r * A r j
  have rest (r) (h : r ∈ T) : r ∉ H := fun i => disjoint_left.mp dt i h
  have cap (r) (h : r ∈ T) : (∑ i ∈ H, A i r) ≤ 2 := by
    have ne : r ≠ w := by rintro rfl; exact rest _ h hw
    have a := hc r (mem_erase.mpr ⟨ne,mem_union_right _ h⟩)
    rw [sum_union dt,ht r h] at a
    omega
  have bound (q) (hq : q ∈ H.erase w) :
      (∑ i ∈ H, A i q) + (∑ r ∈ T, A r q) ≤ D q := by
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    rw [← sum_union dt]
    exact hc q (mem_erase.mpr ⟨ne,mem_union_left _ h⟩)
  let B := ∏ q ∈ H.erase w, 2*D q
  obtain ⟨x,xw,xb,xe⟩ := payVector H w (fun p => 2*D p) (via T A)
    (viaBound w D A H T bound cap)
    (fun p h => Nat.mul_pos (by decide) (pos p (mem_erase.mp h).2))
  let y := fun p => if p ∈ T then incoming H A x p else 2*x p
  have yh (p) (h : p ∈ H) : y p = 2*x p := if_neg (disjoint_left.mp dt h)
  have yt (p) (h : p ∈ T) : y p = incoming H A x p := if_pos h
  refine ⟨y,by rw [yh w hw];omega,?_,?_⟩
  · intro p
    by_cases hr : p ∈ T
    · rw [yt p hr]
      calc
        _ ≤ ∑ i ∈ H, B * A i p := sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (xb i))
        _ = (∑ i ∈ H, A i p) * B := by rw [← mul_sum,mul_comm]
        _ ≤ _ := Nat.mul_le_mul_right B (cap p hr)
    · rw [show y p = 2*x p from if_neg hr]
      exact Nat.mul_le_mul_left _ (xb p)
  intro q hq
  obtain ⟨ne,h⟩ := mem_erase.mp hq
  have expand : incoming (H ∪ T) A y q =
      (∑ i ∈ H, 2*x i * A i q) + ∑ r ∈ T, incoming H A x r * A r q := by
    unfold incoming
    rw [sum_union dt]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun p hp => by rw [yh p hp])
      (sum_congr rfl fun p hp => by rw [yt p hp])
  rw [expand]
  rcases mem_union.mp h with hi|ht'
  · rw [← viaIn A H T x q,xe q (mem_erase.mpr ⟨ne,hi⟩),yh q hi]
    ring
  · rw [yt q ht',ht q ht',sum_eq_zero (s:=T) (fun r hr => by rw [h0 r hr q ht',mul_zero]),
      add_zero,mul_comm 2]
    unfold incoming
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring

variable (G : ℕ → ℕ)

theorem viaPaid :
    let incoming (Z : Finset ℕ) (A : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (q : ℕ) : ℕ := ∑ p ∈ Z, x p * A p q
    ∀ (_hp : ∀ p ∈ Z, Nat.Prime p) (_hw : w ∈ Z)
      (_hg : ∀ p ∈ Z, p^(D p) < G p)
      (_hd : (∏ p ∈ Z, G p) ∣ w * ∏ p ∈ Z, p^(D p))
      (y : ℕ → ℕ) (B : ℕ) (_yw : 0 < y w) (_yb : ∀ p, y p ≤ B)
      (_ye : ∀ q ∈ Z.erase w, incoming Z (fun i j => (G i).factorization j) y q = D q * y q),
    w * (∏ p ∈ Z, p^(D p))^B ≤ (∏ p ∈ Z, G p)^B := by
  intro incoming hp hw hg hd y B yw yb ye
  let mass (Z : Finset ℕ) (F x : ℕ → ℕ) := ∏ p ∈ Z, F p ^ x p
  let F := fun p => p^(D p)
  let A := fun p q => (G p).factorization q
  have pf : ∀ p ∈ Z, 0 < F p := fun p h => pow_pos (hp p h).pos _
  have pg : ∀ p ∈ Z, 0 < G p := fun p h => (pf p h).trans (hg p h)
  have cap := valuationCap Z w D G hp hw pg hd
  have bal : ∀ q, q ≠ w → (mass Z G y).factorization q =
      (mass Z F y).factorization q := by
    intro q hn
    unfold F
    rw [massVal Z G pg,massPrime Z D hp]
    by_cases hi : q ∈ Z
    · rw [if_pos hi]
      exact ye q (mem_erase.mpr ⟨hn,hi⟩)
    · rw [if_neg hi]
      have h0 : (∑ p ∈ Z, A p q) = 0 :=
        Nat.eq_zero_of_le_zero (by simpa only [A,if_neg hi] using cap q hn)
      apply Nat.eq_zero_of_le_zero
      calc
        _ ≤ ∑ p ∈ Z, B * A p q :=
          sum_le_sum (fun p _ => Nat.mul_le_mul_right _ (yb p))
        _ = 0 := by rw [← mul_sum,h0,mul_zero]
  have hM := massPos Z pf y
  have hwle := onlySurplus w (hp w hw) hM (massLt Z w G F pf hg hw yw) bal
  apply le_of_mul_le_mul_left _ hM
  calc
    _ = w * mass Z F y * (∏ p ∈ Z, F p)^B := by unfold F; ring
    _ ≤ mass Z G y * (∏ p ∈ Z, F p)^B :=
      Nat.mul_le_mul_right _ hwle
    _ ≤ _ := massCross Z G F (fun p h => (hg p h).le) yb

theorem price (H T : Finset ℕ) (hw : w ∈ H) (dt : Disjoint H T)
    (hp : ∀ i ∈ H ∪ T, Nat.Prime i)
    (hg : ∀ i ∈ H ∪ T, i^(D i) < G i)
    (pos : ∀ i ∈ H, 0 < D i)
    (ht : ∀ r ∈ T, D r = 2)
    (h0 : ∀ r ∈ T, ∀ t ∈ T, ¬ t ∣ G r)
    {b : ℕ} (he : b*(∏ p ∈ H ∪ T, G p) = w*(∏ p ∈ H ∪ T, p^(D p))) :
    let B := 2 * ∏ p ∈ H.erase w, 2*D p
    w*b^B ≤ w^B := by
  intro B
  let Z := H ∪ T
  let F := fun i => i^(D i)
  let A := fun i j => (G i).factorization j
  have pf : ∀ i ∈ Z, 0 < F i := fun i h => pow_pos (hp i h).pos _
  have pg : ∀ i ∈ Z, 0 < G i := fun i h => (pf i h).trans (hg i h)
  have hz : w ∈ Z := mem_union_left _ hw
  have hd : (∏ i ∈ Z, G i) ∣ w*(∏ i ∈ Z, i^(D i)) := by
    rw [← show b*(∏ p ∈ Z, G p) = w*(∏ p ∈ Z,p^(D p)) from he]
    exact dvd_mul_left _ _
  have hc := valuationCap Z w D G hp hz pg hd
  obtain ⟨y,yw,yb,ye⟩ := compressed w D A H T hw dt
    (by
      intro j hj
      obtain ⟨n,t⟩ := mem_erase.mp hj
      exact (hc j n).trans_eq (if_pos t)) pos ht
    (fun r hr t ht' => Nat.factorization_eq_zero_of_not_dvd (h0 r hr t ht'))
  have hh : w*(∏ i ∈ Z, F i)^B ≤ (∏ i ∈ Z, G i)^B :=
    viaPaid Z w D G hp hz hg hd y B yw yb ye
  have v : 0 < (∏ i ∈ Z, F i)^B := pow_pos (prod_pos pf) _
  apply le_of_mul_le_mul_right _ v
  calc
    _ = b^B*(w * (∏ p ∈ Z, F p)^B) := by ring
    _ ≤ b^B*(∏ p ∈ Z, G p)^B := Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [← mul_pow,← mul_pow]
      exact congrArg (fun n : ℕ => n^B) he

end Records

/- For E = 1 write q for the unique repeated prime other than w.
   A single supplier of the required power of w has a small cofactor.
   Its residue modulo q² rules out one of the possible congruence classes. -/
section Mixed
theorem geo_pos :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ (p e : ℕ),
    0 < geom p e := by
  intro geom p e
  unfold geom
  rw [sum_range_succ']
  simp

theorem geo_residue :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ (q e : ℕ) (_he : 0 < e),
    geom q e ≡ q+1 [MOD q^2] := by
  intro geom q e he
  obtain ⟨j,hj⟩ : ∃ j, 2*e+1 = j+1+1 := ⟨2*e-1,by omega⟩
  unfold geom
  rw [hj,sum_range_succ',sum_range_succ']
  have eq : (∑ i ∈ range j, q^(i+1+1)) ≡ 0 [MOD q^2] :=
    Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun i _ => pow_dvd_pow _ (by omega))
  simpa only [pow_zero,pow_one,zero_add] using (eq.add_right q).add_right 1

theorem geo_lt :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {q : ℕ} (_hq : 1 < q) (e : ℕ),
    geom q e < q^(2*e+1) := by
  intro geom q hq e
  have hi : ∀ n : ℕ, (∑ i ∈ range n, q^i) < q^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (q^n) (show 2 ≤ q by omega)]
  exact hi _

theorem geom_id :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {q : ℕ} (_hq : 1 < q) (e : ℕ),
    geom q e * (q-1)+1 = q^(2*e+1) := by
  intro geom q hq e
  have hi : ∀ n : ℕ, (∑ i ∈ range n, q^i)*(q-1)+1=q^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      nlinarith [congrArg (fun a => q^n*a) (Nat.sub_add_cancel hq.le)]
  exact hi _

theorem short_cofactor :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {p w e j t : ℕ} (_hp : 1 < p) (_hw : 1 < w)
      (_he : 0 < e) (_ht : t ≤ p)
      (_h : geom p e = w^(2*j+1)*t) (_d : p^2 ∣ geom w j),
    False := by
  intro geom p w e j t hp hw he ht h d
  have s : w^(2*j+1) ≡ 1 [MOD p^2] := by
    rw [← geom_id hw]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d (w-1))).add_right 1
  have r : geom p e ≡ p+1 [MOD p^2] := geo_residue p e he
  rw [h] at r
  have r' : t ≡ p+1 [MOD p^2] := by
    simpa only [one_mul] using (s.mul_right t).symm.trans r
  have sq : p+1 < p^2 := by nlinarith
  have := r'.eq_of_lt_of_lt (by omega) sq
  omega

theorem soloArithmetic :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {q w e j b R C : ℕ}
      (_pq : q.Prime) (_pw : w.Prime) (_he : 2 ≤ e) (_hj : 1 ≤ j)
      (_hb : 0 < b) (_bw : b < w) (_Rp : 0 < R) (_Rq : R ≤ q) (_Cq : C ∣ q)
      (_donor : w^(2*j+1) ∣ geom q e)
      (_payment : b * geom w j * C * geom q e = w^(2*j+1) * (q^(2*e) * R)),
    False := by
  intro geom q w e j b R C pq pw he hj hb bw Rp Rq Cq donor payment
  have gp := geo_pos q e
  have bound : w < q^(2*e-2) := by
    have le : w^3 ≤ geom q e :=
      (Nat.pow_le_pow_right pw.pos (by omega)).trans (Nat.le_of_dvd gp donor)
    have hi : geom q e < (q^(2*e-2))^3 := by
      rw [← pow_mul]
      exact (geo_lt pq.one_lt e).trans_le (Nat.pow_le_pow_right pq.pos (by omega))
    exact lt_of_not_ge fun h => hi.not_ge ((Nat.pow_le_pow_left h 3).trans le)
  obtain ⟨t,ht⟩ := donor
  have cp : q.Coprime t :=
    pq.coprime_iff_not_dvd.mpr (fun h => geomNondiv pq e
      (by change q ∣ geom q e; rw [ht]; exact dvd_mul_of_dvd_right h _))
  have can : b*geom w j*C*t = q^(2*e)*R := by
    apply Nat.mul_left_cancel (pow_pos pw.pos (2*j+1))
    rw [ht] at payment
    rw [← payment]
    ring
  have tr : t ∣ R := by
    apply (cp.symm.pow_right (2*e)).dvd_of_dvd_mul_left
    rw [← can]
    exact dvd_mul_left _ _
  have d : q^(2*e) ∣ b*geom w j*C := by
    apply (cp.pow_left (2*e)).dvd_of_dvd_mul_right
    rw [can]
    exact dvd_mul_right _ _
  have gw := geo_pos w j
  have dp := (Nat.mul_pos hb gw).ne'
  have d' : q^(2*e) ∣ b * geom w j * q := d.trans (Nat.mul_dvd_mul_left _ Cq)
  have val := (pq.pow_dvd_iff_le_factorization (Nat.mul_pos (Nat.mul_pos hb gw) pq.pos).ne').mp d'
  rw [Nat.factorization_mul dp pq.ne_zero,Nat.factorization_mul hb.ne' gw.ne',
    Finsupp.add_apply,Finsupp.add_apply,pq.factorization_self] at val
  have bn : b.factorization q < 2*e-2 := by
    by_contra! h
    exact (bw.trans bound).not_ge
      (Nat.le_of_dvd hb ((pq.pow_dvd_iff_le_factorization hb.ne').mpr h))
  exact short_cofactor pq.one_lt pw.one_lt (by omega)
    ((Nat.le_of_dvd Rp tr).trans Rq) ht
    ((pq.pow_dvd_iff_le_factorization gw.ne').mpr (by omega))

theorem simpGeom :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ (p : ℕ),
    geom p 1 = p^2+p+1 := by
  intro geom p
  norm_num [geom,sum_range_succ]
  ring

theorem loneRatio :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1)
      (_red : w%3 ≠ 1),
    let T := (Z.erase w).erase q
    w^(2*g w+1) ∣ geom q (g q) ∧
    b*geom w (g w)*(∏ p ∈ T, geom p (g p))*geom q (g q) =
      w^(2*g w+1)*(q^(2*g q)*∏ p ∈ T, p^(2*g p)) := by
  intro geom Z w q b g hw hz hq ne hp hb bl he simple red
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  intro T
  have qz := mem_erase.mpr ⟨ne,hq⟩
  have a1 := (hp w hz).1
  have cp : w.Coprime b :=
    a1.coprime_iff_not_dvd.mpr (fun h => bl.not_ge (Nat.le_of_dvd hb h))
  have c2 : w.Coprime (∏ p ∈ T, geom p (g p)) := by
    apply Nat.Coprime.prod_right
    intro p h
    obtain ⟨nq,h⟩ := mem_erase.mp h
    obtain ⟨nw,hp'⟩ := mem_erase.mp h
    rw [simple p hp' nw nq,simpGeom]
    apply a1.coprime_iff_not_dvd.mpr
    exact fun d => red ((congruence3 a1 d).resolve_left hw.ne')
  have cp' := ((cp.mul_right (a1.coprime_iff_not_dvd.mpr
    (geomNondiv a1 (g w)))).mul_right c2).pow_left (2*g w+1)
  have eq : b*geom w (g w)*(∏ p ∈ T, geom p (g p))*geom q (g q) =
      w^(2*g w+1)*(q^(2*g q)*∏ p ∈ T, p^(2*g p)) := by
    rw [← Z.mul_prod_erase (fun p => geom p (g p)) hz,
      ← Z.mul_prod_erase (fun p => p^(2*g p)) hz,
      ← (Z.erase w).mul_prod_erase (fun p => geom p (g p)) qz,
      ← (Z.erase w).mul_prod_erase (fun p => p^(2*g p)) qz] at he
    rw [pow_succ']
    unfold T
    linear_combination he
  exact ⟨cp'.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right _ _), eq⟩

theorem noThreeSingle :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q : ℕ} (g : ℕ → ℕ)
      (_hq : q ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1)
      (_red : w%3 ≠ 1) (_no : 3 ∉ Z)
      (_cl : ∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z),
    let T := (Z.erase w).erase q
    (∏ p ∈ T, geom p (g p)) ∣ q ∧ (∏ p ∈ T, p^(2*g p)) ≤ q := by
  intro geom Z w q g hq hp simple red no cl
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  intro T
  have q3 : 3 < q := by
    obtain ⟨pr,⟨a,h⟩,_⟩ := hp q hq
    have hh : q ≠ 3 := by rintro rfl;exact no hq
    have := pr.two_le
    omega
  have unique : ∀ p ∈ T, g p = 1 ∧ p^2+p+1 = q := by
    intro p h
    obtain ⟨nq,h⟩ := mem_erase.mp h
    obtain ⟨nw,hi⟩ := mem_erase.mp h
    have gp := simple p hi nw nq
    have force : ∀ {t : ℕ}, t.Prime → t ∣ p^2+p+1 → t = q := by
      intro t pr d
      have tm := cl p hi gp t pr d
      have tr := (congruence3 pr d).resolve_left (by rintro rfl;exact no tm)
      by_contra nt
      have tw : t ≠ w := by rintro rfl;exact red tr
      apply no
      apply cl t tm (simple t tm tw nt) 3 Nat.prime_three
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.add_mod (t^2) t 3,Nat.pow_mod,tr]
    have pp := Nat.eq_prime_pow_of_unique_prime_dvd (p := q)
      (show p^2+p+1 ≠ 0 by omega) force
    rw [purePrime (hp p hi).1 (hp q hq).1 q3 pp,pow_one] at pp
    exact ⟨gp,pp⟩
  rcases T.eq_empty_or_nonempty with he|hs
  · rw [he,prod_empty,prod_empty]; exact ⟨one_dvd _,(hp q hq).1.pos⟩
  obtain ⟨p,pT⟩ := hs
  obtain ⟨gp,pp⟩ := unique p pT
  have st : T = {p} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨pT,?_⟩
    intro r hr
    have := (unique r hr).2
    nlinarith
  rw [st,prod_singleton,prod_singleton,gp,simpGeom,pp,mul_one]
  exact ⟨dvd_refl _,by omega⟩

theorem forceThree :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_pw : w.Prime) (_h3 : 3 ∈ Z) (_hq : q ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1)
      (_red : w%3 ≠ 1)
      (_cl : ∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z)
      (_cap3 : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 2*g 3),
    q = 3 ∨ q = 13 ∨ q = 61 ∨ q = 97 := by
  intro geom Z w q g hw pw h3 hq hp simple red cl cap3
  let closeSimple (Z : Finset ℕ) (w : ℕ) :=
    ∀ p ∈ Z, p ≠ w → ∀ q : ℕ, q.Prime → q ∣ p^2+p+1 → q ∈ Z
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  by_cases q3 : q = 3
  · exact .inl q3
  have qq : 3 < q := by
    obtain ⟨pr,⟨a,h⟩,_⟩ := hp q hq
    have := pr.two_le
    omega
  have hh : 3 ∈ Z.erase w := mem_erase.mpr ⟨hw.ne,h3⟩
  have c : closeSimple (Z.erase w) q := by
    intro p h np t pt hd
    obtain ⟨nw,ph⟩ := mem_erase.mp h
    have n : t ≠ w := by
      rintro rfl
      exact red ((congruence3 pw hd).resolve_left hw.ne')
    exact mem_erase.mpr ⟨n,cl p ph (simple p ph nw np) t pt hd⟩
  right
  apply forceW qq hh c
  apply noRedGap (G:=fun p => geom p (g p))
  · intro p h ne
    obtain ⟨nw,ph⟩ := mem_erase.mp h
    rw [simple p ph nw ne,simpGeom]
  · rw [simple 3 h3 hw.ne (Ne.symm q3),mul_one] at cap3
    exact (sum_le_sum_of_subset (erase_subset _ _)).trans cap3

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem noCube :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {w q : ℕ} (_hw : 3 < w) (_hq : q = 3 ∨ q = 13 ∨ q = 61 ∨ q = 97),
    ¬ w^3 ∣ geom q 2 := by
  intro geom w q hw hq
  have low : geom q 2 < 450^3 := by
    rcases hq with rfl|rfl|rfl|rfl <;> decide
  intro hd
  have small : w < 450 := by
    by_contra! h
    exact low.not_ge ((Nat.pow_le_pow_left h 3).trans (Nat.le_of_dvd (geo_pos _ _) hd))
  have checked : ∀ x ∈ Ico 4 450, ¬ x^3 ∣ 121 ∧ ¬ x^3 ∣ 30941 ∧ ¬ x^3 ∣ 14076605 ∧ ¬ x^3 ∣ 89451461 := by decide
  have test := checked w (mem_Ico.mpr ⟨hw,small⟩)
  rcases hq with rfl|rfl|rfl|rfl
  · rw [show geom 3 2 = 121 by decide] at hd
    exact test.1 hd
  · rw [show geom 13 2 = 30941 by decide] at hd
    exact test.2.1 hd
  · rw [show geom 61 2 = 14076605 by decide] at hd
    exact test.2.2.1 hd
  · rw [show geom 97 2 = 89451461 by decide] at hd
    exact test.2.2.2 hd

theorem outsideClass :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_heavy : 2 ≤ g q)
      (_red : w%3 ≠ 1)
      (_cl : ∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z)
      (_cap3 : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 2*g 3),
    3 ∈ Z ∧ (q = 3 ∨ q = 13 ∨ q = 61 ∨ q = 97) ∧ 3 ≤ g q := by
  intro geom Z w q b g hw hz hq ne hp hb bl he simple heavy red cl cap3
  have pw := (hp w hz).1
  have hg := (hp w hz).2.2
  obtain ⟨dw,eq⟩ := loneRatio g hw hz hq ne hp hb bl he simple red
  have h3 : 3 ∈ Z := by
    by_contra no
    obtain ⟨d,l⟩ := noThreeSingle g hq hp simple red no cl
    exact soloArithmetic (hp q hq).1 pw heavy hg hb bl
      (prod_pos fun p h => pow_pos (hp p (mem_erase.mp (mem_erase.mp h).2).2).1.pos _)
      l d dw eq
  have list := forceThree g hw pw h3 hq hp simple red cl cap3
  refine ⟨h3,list,?_⟩
  by_contra! h
  rw [show g q = 2 by omega] at dw
  exact noCube hw list ((pow_dvd_pow w (by omega : 3 ≤ 2*g w+1)).trans dw)

theorem secondArithmetic :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {q w j b R C : ℕ}
      (_pq : q.Prime) (_pw : w.Prime) (_ne : q ≠ w) (_hj : 2 ≤ j)
      (_hb : 0 < b) (_bw : b < w) (_Rp : 0 < R) (_wr : R < w) (_Cw : C ∣ w)
      (_payment : b * geom w j * C * geom q 2 = w^(2*j+1) * (q^4 * R)),
    False := by
  intro geom q w j b R C pq pw ne hj hb bw Rp wr Cw payment
  have cp : w.Coprime (b*geom w j) :=
    (pw.coprime_iff_not_dvd.mpr (fun h => bw.not_ge (Nat.le_of_dvd hb h))).mul_right
      (pw.coprime_iff_not_dvd.mpr (geomNondiv pw j))
  have d : w^(2*j+1) ∣ C * geom q 2 := by
    apply (cp.pow_left _).dvd_of_dvd_mul_left
    rw [← mul_assoc,payment]
    exact dvd_mul_right _ _
  have wq : w < q := by
    have hi : w^(2*j+1) ≤ C*geom q 2 :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos Cw pw.pos) (geo_pos _ _)) d
    rw [pow_succ'] at hi
    have h4 : w^4 ≤ geom q 2 := by
      apply (Nat.pow_le_pow_right pw.pos (show 4 ≤ 2*j by omega)).trans
      exact le_of_mul_le_mul_left (hi.trans
        (Nat.mul_le_mul_right _ (Nat.le_of_dvd pw.pos Cw))) pw.pos
    by_contra! ht
    have hn : q+1 ≤ w := by omega
    have a := Nat.pow_le_pow_left hn 4
    have lt : geom q 2 < (q+1)^4 := by
      norm_num [geom,sum_range_succ]
      have := pq.pos
      nlinarith [pow_pos pq.pos 3]
    exact lt.not_ge (a.trans h4)
  obtain ⟨t,ht⟩ := d
  have eq : b*geom w j*t = q^4*R := by
    apply Nat.mul_left_cancel (pow_pos pw.pos (2*j+1))
    rw [← payment,mul_assoc (b*geom w j) C,ht]
    ring
  have qt : q.Coprime t := by
    have h1 : q.Coprime C := pq.coprime_iff_not_dvd.mpr (fun h =>
      ne ((pw.eq_one_or_self_of_dvd _ (h.trans Cw)).resolve_left pq.ne_one))
    have hc := h1.mul_right (pq.coprime_iff_not_dvd.mpr (geomNondiv pq 2))
    rw [ht] at hc
    exact pq.coprime_iff_not_dvd.mpr (fun h => pq.coprime_iff_not_dvd.mp hc
      (dvd_mul_of_dvd_right h _))
  have tr : t ∣ R := by
    apply (qt.symm.pow_right 4).dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_left _ _
  have gw : q^2 ∣ geom w j := by
    have qb := pq.coprime_iff_not_dvd.mpr
      (fun h => (bw.trans wq).not_ge (Nat.le_of_dvd hb h))
    apply dvd_trans (pow_dvd_pow q (show 2 ≤ 4 by decide))
    apply (qb.pow_left 4).dvd_of_dvd_mul_left
    apply (qt.pow_left 4).dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_mul_right _ _
  rcases pw.eq_one_or_self_of_dvd C Cw with rfl'|rfl'
  · rw [rfl',one_mul] at ht
    exact short_cofactor pq.one_lt pw.one_lt (by decide)
      ((Nat.le_of_dvd Rp tr).trans (wr.trans wq).le) ht gw
  · have qd := (dvd_pow_self q (by decide : 2 ≠ 0)).trans gw
    have s : w^(2*j+1) ≡ 1 [MOD q] := by
      rw [← geom_id pw.one_lt]
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left qd (w-1))).add_right 1
    have u : geom q 2 ≡ 1 [MOD q] := by
      rw [show geom q 2 = q*(q^3+q^2+q+1)+1 by norm_num [geom,sum_range_succ];ring]
      simp
    rw [rfl'] at ht
    have mt : w ≡ t [MOD q] := by
      have m := (u.mul_left w).symm
      rw [ht] at m
      simpa using m.trans (s.mul_right t)
    have tw := (Nat.le_of_dvd Rp tr).trans_lt wr
    exact tw.ne' (mt.eq_of_lt_of_lt wq (tw.trans wq))

theorem otherDirection :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_heavy : g q = 2)
      (_wr : w%3 = 1) (_no : 3 ∉ Z)
      (_cl : ∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z),
    q%3 = 1 := by
  intro geom Z w q b g hz hq ne hp hb bl he simple heavy wr no cl
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  by_contra qr
  let T := (Z.erase w).erase q
  have pw := (hp w hz).1
  have gw : 2 ≤ g w := by
    have := (hp w hz).2.2
    by_contra! h
    exact no (cl w hz (by omega) 3 Nat.prime_three (divThreeGeom wr))
  have qz := mem_erase.mpr ⟨ne,hq⟩
  have eq : b*geom w (g w)*(∏ p ∈ T, geom p (g p))*geom q (g q) =
      w^(2*g w+1)*(q^(2*g q)*∏ p ∈ T, p^(2*g p)) := by
    rw [← Z.mul_prod_erase (fun p => geom p (g p)) hz,
      ← Z.mul_prod_erase (fun p => p^(2*g p)) hz,
      ← (Z.erase w).mul_prod_erase (fun p => geom p (g p)) qz,
      ← (Z.erase w).mul_prod_erase (fun p => p^(2*g p)) qz] at he
    rw [pow_succ']
    unfold T
    linear_combination he
  have sw := noThreeSingle (w:=q) g hz hp
    (fun p h a b => simple p h b a) qr no cl
  dsimp only at sw
  rw [Finset.erase_right_comm] at sw
  have pr : ∀ p ∈ T, 0 < p^(2*g p) := fun p h =>
    pow_pos (hp p (mem_erase.mp (mem_erase.mp h).2).2).1.pos _
  have lt : (∏ p ∈ T, p^(2*g p)) < w := by
    rcases T.eq_empty_or_nonempty with r|r
    · rw [r,prod_empty]; exact pw.one_lt
    have ll : ∀ p ∈ T, p^(2*g p) < geom p (g p) := by
      intro p h
      obtain ⟨a,h⟩ := mem_erase.mp h
      obtain ⟨b,ph⟩ := mem_erase.mp h
      rw [simple p ph b a,simpGeom,mul_one]
      omega
    obtain ⟨p,ph⟩ := r
    exact (prod_lt_prod pr (fun p h => (ll p h).le) ⟨p,ph,ll p ph⟩).trans_le
      (Nat.le_of_dvd pw.pos sw.1)
  rw [heavy] at eq
  exact secondArithmetic (hp q hq).1 pw ne gw hb bl (prod_pos pr) lt sw.1 eq

end Mixed

/- In the remaining case without 3, the product estimates give w < 400. -/
section Caps

theorem capMin :
    let RatioCap (T : Finset ℕ) (n d : ℕ) :=
      d*(∏ p ∈ T, p) ≤ n*(∏ p ∈ T, (p-1))
    ∀ {T : Finset ℕ} {r k : ℕ} (_h : 1 < r)
      (_card : T.card ≤ k) (_min : ∀ p ∈ T, r ≤ p),
    RatioCap T (r^k) ((r-1)^k) := by
  intro RatioCap T r k _h card min
  have l : (∏ p ∈ T, (r-1)*p) ≤ ∏ p ∈ T, r*(p-1) := by
    refine prod_le_prod' fun p hp => ?_
    have := min p hp
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
    omega
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at l
  have h' := Nat.pow_le_pow_left (Nat.sub_le r 1) (k-T.card)
  unfold RatioCap
  calc
    _ = (r-1)^(k-T.card)*((r-1)^T.card * ∏ p ∈ T, p) := by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel card]
    _ ≤ r^(k-T.card)*(r^T.card*∏ p ∈ T, (p-1)) := Nat.mul_le_mul h' l
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel card]

theorem capSplit :
    let RatioCap (T : Finset ℕ) (n d : ℕ) :=
      d*(∏ p ∈ T, p) ≤ n*(∏ p ∈ T, (p-1))
    ∀ {T : Finset ℕ} {P : ℕ → Prop} [_decP : DecidablePred P]
      {a b c d : ℕ} (_h : RatioCap (T.filter P) a b)
      (_j : RatioCap (T.filter fun p => ¬P p) c d),
    RatioCap T (a*c) (b*d) := by
  intro RatioCap T P decP a b c d h j
  unfold RatioCap at *
  have l := Nat.mul_le_mul h j
  rw [mul_mul_mul_comm b,mul_mul_mul_comm a,prod_filter_mul_prod_filter_not,
    prod_filter_mul_prod_filter_not] at l
  exact l

theorem capIns :
    let RatioCap (T : Finset ℕ) (n d : ℕ) :=
      d*(∏ p ∈ T, p) ≤ n*(∏ p ∈ T, (p-1))
    ∀ {T : Finset ℕ} {p a b r : ℕ} (_np : p ∉ T)
      (_hp : r ≤ p) (_hr : 1 ≤ r) (_h : RatioCap T a b),
    RatioCap (insert p T) (r*a) ((r-1)*b) := by
  intro RatioCap T p a b r np hp _hr h
  have pp : (r-1)*p ≤ r*(p-1) := by rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one];omega
  unfold RatioCap at *
  rw [prod_insert np,prod_insert np,mul_mul_mul_comm (r-1),mul_mul_mul_comm r]
  exact Nat.mul_le_mul pp h

theorem capW :
    let RatioCap (T : Finset ℕ) (n d : ℕ) :=
      d*(∏ p ∈ T, p) ≤ n*(∏ p ∈ T, (p-1))
    ∀ {w b a d : ℕ} {T : Finset ℕ} (_h : RatioCap T a d)
      (_hp : ∀ p ∈ T, 1 < p) (_hd : 0 < d)
      (_hi : w*(∏ p ∈ T, (p-1)) ≤ b*∏ p ∈ T, p)
      (_lim : 20*a ≤ 29*d),
    20*w ≤ 29*b := by
  intro RatioCap w b a d T h hp hd hi lim
  have pos : 0 < ∏ p ∈ T, (p-1) := prod_pos fun p hx => Nat.sub_pos_of_lt (hp p hx)
  unfold RatioCap at h
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hd pos)
  calc
    _ = 20*d*(w*∏ p ∈ T, (p-1)) := by ring
    _ ≤ 20*d*(b*∏ p ∈ T,p) := Nat.mul_le_mul_left _ hi
    _ = 20*b*(d*∏ p ∈ T,p) := by ring
    _ ≤ 20*b*(a*∏ p ∈ T,(p-1)) := Nat.mul_le_mul_left _ h
    _ = 20*a*(b*∏ p ∈ T,(p-1)) := by ring
    _ ≤ 29*d*(b*∏ p ∈ T,(p-1)) := Nat.mul_le_mul_right _ lim
    _ = _ := by ring

theorem capCut {w b : ℕ} (hb : 0 < b) (hw : 400 ≤ w)
    (le : 20*w ≤ 29*b) (h : w*b^16 ≤ w^16) : False := by
  have x := Nat.pow_le_pow_left le 16
  rw [mul_pow,mul_pow] at x
  have y := (Nat.mul_le_mul_left (20^16) ((Nat.mul_le_mul_right (b^16) hw).trans h)).trans x
  rw [← mul_assoc] at y
  exact (by decide : ¬ (20:ℕ)^16*400 ≤ 29^16) (le_of_mul_le_mul_right y (pow_pos hb _))

theorem capClean :
    ∀ {T : Finset ℕ} {w q b : ℕ} (_q7 : 7 ≤ q)
      (_wp : w ∉ T) (_qp : q ∉ T) (_ne : w ≠ q)
      (_min : ∀ p ∈ T, 5 ≤ p)
      (_types : ∀ p ∈ T, p^2+p+1 = w ∨ p^2+p+1 = q ∨ w*q ∣ p^2+p+1)
      (_count : (T.filter (fun p => q ∣ p^2+p+1)).card ≤ 4)
      (_cost : w*(∏ p ∈ insert w (insert q T), (p-1)) ≤
        b*∏ p ∈ insert w (insert q T), p)
      (_hb : 0 < b) (_paid : w*b^16 ≤ w^16),
    w < 400 := by
  intro T w q b q7 wp qp ne min types count cost hb paid
  let RatioCap (T : Finset ℕ) (n d : ℕ) :=
    d*(∏ p ∈ T, p) ≤ n*(∏ p ∈ T, (p-1))
  by_contra! big
  let P := fun p : ℕ => p^2+p+1 = w
  let Q := fun p : ℕ => p^2+p+1 = q
  let A := T.filter P
  let S := T.filter (fun p => ¬P p)
  let B := S.filter Q
  let M := S.filter (fun p => ¬Q p)
  have wt : w ∉ insert q T := by simp [ne,wp]
  have ca : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp u hu
    have a : p^2+p+1 = w := (mem_filter.mp hp).2
    have e : u^2+u+1 = w := (mem_filter.mp hu).2
    nlinarith
  have la : RatioCap A 20 19 := capMin (r:=20) (by decide) ca (by
    intro p h
    have a : p^2+p+1 = w := (mem_filter.mp h).2
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show p ≤ 19 by omega) 2])
  have mw (p) (h : p ∈ M) : w*q ≤ p^2+p+1 ∧ w*q ∣ p^2+p+1 := by
    obtain ⟨t,nq⟩ := mem_filter.mp h
    obtain ⟨s,nw⟩ := mem_filter.mp t
    have d := ((types p s).resolve_left nw).resolve_left nq
    exact ⟨Nat.le_of_dvd (by omega) d,d⟩
  have cm : M.card ≤ 4 := by
    apply le_trans _ count
    apply card_le_card
    intro p h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
      (dvd_mul_left q w).trans (mw p h).2⟩
  have high : ∀ p ∈ insert w (insert q T), 1 < p := by
    intro p h
    simp only [mem_insert] at h
    rcases h with rfl|rfl|h
    · omega
    · omega
    · have := min p h;omega
  apply capCut hb big _ paid
  by_cases ql : 31 ≤ q
  · have cb : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp u hu
      have a : p^2+p+1 = q := (mem_filter.mp hp).2
      have e : u^2+u+1 = q := (mem_filter.mp hu).2
      nlinarith
    have lb : RatioCap B 5 4 := capMin (r:=5) (by decide) cb
      (fun p h => min p (mem_filter.mp (mem_filter.mp h).1).1)
    have lm := capMin (T:=M) (r:=111) (by decide) cm (by
      intro p h
      by_contra! l
      nlinarith [Nat.pow_le_pow_left (show p ≤ 110 by omega) 2,
        Nat.mul_le_mul big ql,(mw p h).1])
    have ls := capSplit (T:=S) (P:=Q) lb lm
    have lt := capSplit (T:=T) (P:=P) la ls
    exact capW (capIns wt big (by decide) (capIns qp ql (by decide) lt))
      high (by decide) cost (by decide)
  · have hS : S = M := by
      symm
      apply filter_true_of_mem
      intro p h e
      have f := min p (mem_filter.mp h).1
      dsimp [Q] at e
      nlinarith [Nat.pow_le_pow_left f 2]
    have lm := capMin (T:=M) (r:=52) (by decide) cm (by
      intro p h
      by_contra! l
      nlinarith [Nat.pow_le_pow_left (show p ≤ 51 by omega) 2,
        Nat.mul_le_mul big q7,(mw p h).1])
    rw [← hS] at lm
    have lt := capSplit (T:=T) (P:=P) la lm
    exact capW (capIns wt big (by decide) (capIns qp q7 (by decide) lt))
      high (by decide) cost (by decide)

end Caps

/- Check the resulting finite list of q using prime factors of G(q,2). -/
section Certificates

-- Binary power identity from @MonMothma1ABY in the ancestor reduction
-- oeis-a193072.R2.H2.R1.H2.R1, restated here for the small prime certificates.
theorem cert_pow (p a t : ℕ) :
    (a : ZMod p)^t =
      ((Nat.binaryRec (motive := fun _ => ℕ) 1
        (fun b _ v => (v^2 * a^b.toNat) % p) t : ℕ) : ZMod p) := by
  induction t using Nat.binaryRec with
  | zero => rw [Nat.binaryRec_zero,pow_zero,Nat.cast_one]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl,rfl⟩
      simp
    rw [Nat.binaryRec_eq b n (.inr (by cases b <;> simp_all)),ZMod.natCast_mod]
    rw [show Nat.bit b n = n*2+b.toNat by cases b <;> simp [Nat.bit] <;> omega, pow_add,
      pow_mul, ih,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

theorem certList {q : ℕ} (pr : q.Prime) (l : List ℕ) (hl : ∀ a ∈ l, Nat.Prime a)
    (div : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact False.elim (pr.not_dvd_one div)
  | cons a l ih =>
    rw [List.prod_cons] at div
    rcases pr.dvd_mul.mp div with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr (hl a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun p m => hl p (List.mem_cons_of_mem _ m)) h))

theorem makeCert :
    let powRem (p a t : ℕ) := Nat.binaryRec (motive := fun _ => ℕ) 1
        (fun b _ v => (v^2 * a^b.toNat) % p) t
    ∀ (p a : ℕ) (l : List ℕ) (_f : p-1 = l.prod)
      (_hl : ∀ r ∈ l, Nat.Prime r)
      (_top : powRem p a (p-1) = 1)
      (_sub : ∀ r ∈ l, powRem p a ((p-1)/r) % p ≠ 1 % p),
    Nat.Prime p := by
  intro powRem p a l f hl top sub
  apply lucas_primality _ (a : ZMod p)
  · rw [cert_pow]
    change ((powRem p a (p-1) : ℕ) : ZMod p) = 1
    rw [top,Nat.cast_one]
  intro q hq hd
  rw [f] at hd
  intro he
  apply sub q (certList hq l hl hd)
  rw [cert_pow] at he
  exact (ZMod.natCast_eq_natCast_iff _ 1 p).mp (he.trans Nat.cast_one.symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r3500201 : Nat.Prime 3500201 :=
  makeCert 3500201 3 [2,2,2,5,5,11,37,43] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r28792661 : Nat.Prime 28792661 :=
  makeCert 28792661 2 [2,2,5,13,37,41,73] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r39449441 : Nat.Prime 39449441 :=
  makeCert 39449441 7 [2,2,2,2,2,5,79,3121] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r262209281 : Nat.Prime 262209281 :=
  makeCert 262209281 3 [2,2,2,2,2,2,2,2,5,127,1613] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r104670301 : Nat.Prime 104670301 :=
  makeCert 104670301 11 [2,2,3,5,5,7,49843] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r1394714501 : Nat.Prime 1394714501 :=
  makeCert 1394714501 2 [2,2,5,5,5,97,149,193] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r11106421 : Nat.Prime 11106421 :=
  makeCert 11106421 2 [2,2,3,5,13,29,491] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r5908670381 : Nat.Prime 5908670381 :=
  makeCert 5908670381 2 [2,2,5,139,277,7673] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r12936304421 : Nat.Prime 12936304421 :=
  makeCert 12936304421 2 [2,2,5,13,13,41,277,337] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r19408913261 : Nat.Prime 19408913261 :=
  makeCert 19408913261 2 [2,2,5,11,17,373,13913] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r24903325661 : Nat.Prime 24903325661 :=
  makeCert 24903325661 2 [2,2,5,199,397,15761] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r427001 : Nat.Prime 427001 :=
  makeCert 427001 6 [2,2,2,5,5,5,7,61] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r384481 : Nat.Prime 384481 :=
  makeCert 384481 7 [2,2,2,2,2,3,3,3,5,89] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

theorem survivesPrime :
    let survives (x : ℕ) : Prop :=
      ∀ d ∈ ([2,3,5,7,11,13,17,19,37,73,43,61,109] : List ℕ), d ∣ x → x = d
    ∀ {x : ℕ} (_h : x.Prime),
    survives x := by
  intro survives x h d hd hv
  have hn : ∀ d ∈ ([2,3,5,7,11,13,17,19,37,73,43,61,109] : List ℕ), d ≠ 1 := by decide
  exact ((h.eq_one_or_self_of_dvd d hv).resolve_left (hn d hd)).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem rangeSmall :
    let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
    let survives (x : ℕ) : Prop :=
      ∀ d ∈ ([2,3,5,7,11,13,17,19,37,73,43,61,109] : List ℕ), d ∣ x → x = d
    ∀ x ∈ Ico 5 400, x%3 = 1 → survives x → x ∈ qs := by
  intro qs survives
  unfold survives qs
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem rangeValues :
    let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
    let survives (x : ℕ) : Prop :=
      ∀ d ∈ ([2,3,5,7,11,13,17,19,37,73,43,61,109] : List ℕ), d ∣ x → x = d
    ∀ p ∈ Ico 5 400, p%3 = 2 → survives p →
      survives (p^2+p+1) → p^2+p+1 ∈ qs := by
  intro qs survives
  unfold survives qs
  decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4500 in
theorem exhibit :
    let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
    let Invalid (q r : ℕ) : Prop :=
        r ∣ q^4+q^3+q^2+q+1 ∧ ¬ q ∣ r^2+r+1 ∧
        (400 ≤ r ∨ r%3 ≠ 1) ∧ (400 ≤ r^2+r+1 ∨ r^2+r+1 = 133)
    ∀ (q : ℕ) (_hq : q ∈ qs),
    ∃ r : ℕ, r.Prime ∧ Invalid q r := by
  intro qs Invalid q hq
  simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2801,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨30941,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨911,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨3500201,r3500201,by unfold Invalid;decide⟩
  · exact ⟨131,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨761,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨28792661,r28792661,by unfold Invalid;decide⟩
  · exact ⟨39449441,r39449441,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨191,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨262209281,r262209281,by unfold Invalid;decide⟩
  · exact ⟨41,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨104670301,r104670301,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨1394714501,r1394714501,by unfold Invalid;decide⟩
  · exact ⟨71,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨1361,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11106421,r11106421,by unfold Invalid;decide⟩
  · exact ⟨251,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨5908670381,r5908670381,by unfold Invalid;decide⟩
  · exact ⟨41,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨1051,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨37861,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨12936304421,r12936304421,by unfold Invalid;decide⟩
  · exact ⟨941,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨19408913261,r19408913261,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨24903325661,r24903325661,by unfold Invalid;decide⟩
  · exact ⟨6101,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨427001,r427001,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨30241,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨384481,r384481,by unfold Invalid;decide⟩
  · exact ⟨12421,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨4651,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨541,by norm_num,by unfold Invalid;decide⟩
  · exact ⟨11,by norm_num,by unfold Invalid;decide⟩

theorem qChoice :
    let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
    ∀ {w b q : ℕ} (_pq : q.Prime)
      (_hw : 7 ≤ w) (_hq : 7 ≤ q) (_red : q%3=1) (_ws : w < 400)
      (_hb : 0 < b) (_bw : b < w) (_up : w^2 ≤ 35*b^2)
      (_h : ∀ p : ℕ, p.Prime → p ∣ b → p ≠ q →
        5 ≤ p ∧ p%3=2 ∧ (p^2+p+1 = w ∨ p^2+p+1 = q ∨ w*q ∣ p^2+p+1) ∧
        (p^2+p+1 = w → b < p^2)),
    q ∈ qs := by
  intro qs w b q pq hw hq red ws hb bw up h
  by_cases qlow : q < 400
  · exact rangeSmall q (mem_Ico.mpr ⟨by omega,qlow⟩) red (survivesPrime pq)
  by_contra hn
  have alla (p : ℕ) (pp : p.Prime) (pb : p ∣ b) : p^2+p+1 = w := by
    have pb' := Nat.le_of_dvd hb pb
    obtain ⟨hp,pm,t,_⟩ := h p pp pb (by omega)
    rcases t with t|t|t
    · exact t
    · exact False.elim (hn (t ▸ (rangeValues p (mem_Ico.mpr ⟨hp,by omega⟩)
        pm (survivesPrime pp) (by rw [t];exact survivesPrime pq))))
    · have l := Nat.le_of_dvd (show 0 < p^2+p+1 by omega) t
      have m : p+1 ≤ w := by omega
      nlinarith [Nat.mul_le_mul m (show p+1 ≤ q by omega)]
  have bn : b ≠ 1 := by
    rintro rfl
    nlinarith [Nat.pow_le_pow_left hw 2]
  let p := b.minFac
  have pp : Nat.Prime p := Nat.minFac_prime bn
  have pd : p ∣ b := Nat.minFac_dvd b
  have pp' := Nat.le_of_dvd hb pd
  obtain ⟨pl,_,_,ps⟩ := h p pp pd (by omega)
  have ep := alla p pp pd
  have bl := ps ep
  have be := Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' (p:=p)
    (fun {r} pr rd => by
      have er := alla r pr rd
      nlinarith)
  let e := b.primeFactorsList.length
  change b = p^e at be
  have e1 : e = 1 := by
    have el := (Nat.pow_lt_pow_iff_right pp.one_lt).mp
      (show p^e < p^2 by rw [← be];exact bl)
    have e0 : e ≠ 0 := fun h0 => bn (by simpa [h0] using be)
    omega
  rw [e1,pow_one] at be
  have le : 6*b ≤ w := by nlinarith [Nat.mul_le_mul_right p pl]
  nlinarith [Nat.pow_le_pow_left le 2]

theorem qBlock :
    let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
    ∀ {w q : ℕ} (_hw : w < 400) (_wr : w%3 = 1)
      (_pw : w.Prime) (_hq : q ∈ qs)
      (_ch : ∀ r : ℕ, r.Prime → r ∣ q^4+q^3+q^2+q+1 → r ≠ w →
        r^2+r+1 = w ∨ q ∣ r^2+r+1),
    False := by
  intro qs w q hw wr pw hq ch
  obtain ⟨r,pr,d,nq,nw,f⟩ := exhibit q hq
  have ne : r ≠ w := by intro e;subst r;omega
  have e := (ch r pr d ne).resolve_right nq
  have n : w = 133 := by omega
  rw [n] at pw
  exact (by decide : ¬ Nat.Prime 133) pw

end Certificates

theorem singleDefect :
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {Z : Finset ℕ} {w : ℕ}
      {g : ℕ → ℕ} (_hg : ∀ p ∈ Z, 0 < g p) (_h : defect Z w g = 1),
    ∃ q ∈ Z, q ≠ w ∧ g q = 2 ∧ ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1 := by
  intro defect Z w g hg h
  have some : ∃ q ∈ Z.erase w, 2 ≤ g q := by
    by_contra! he
    have he' : defect Z w g = 0 :=
      sum_eq_zero (fun p m => Nat.sub_eq_zero_of_le (show g p ≤ 1 from
        Nat.le_of_lt_succ (he p m)))
    omega
  obtain ⟨q,m,b⟩ := some
  have b' : g q ≤ 1 + defect Z w g := defectAt Z w g m
  have gq : g q = 2 := by omega
  refine ⟨q,(mem_erase.mp m).2,(mem_erase.mp m).1,gq,?_⟩
  intro p ph ne nq
  unfold defect at h
  rw [← (Z.erase w).add_sum_erase (fun r => g r-1) m,gq] at h
  have a : g p-1 ≤ ∑ r ∈ (Z.erase w).erase q, (g r-1) :=
    single_le_sum (f:=fun r => g r-1) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨ne,ph⟩⟩)
  have := hg p ph
  omega

theorem supportInfo :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p))),
    (∀ q, q ≠ w → (∑ p ∈ Z, (geom p (g p)).factorization q) ≤
        if q ∈ Z then 2*g q else 0) ∧
      (∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z) ∧
      (∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z) := by
  intro geom Z w b g hz hp he
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  have hd : (∏ p ∈ Z, geom p (g p)) ∣ w * ∏ p ∈ Z, p^(2*g p) := by
    rw [← he]; exact dvd_mul_left _ _
  have cap := valuationCap Z w (fun p => 2*g p) (fun p => geom p (g p))
    (fun p h => (hp p h).1) hz (fun p h => geo_pos _ _) hd
  have cl : ∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z := by
    intro p h t pr dq
    by_contra nq
    have nw : t ≠ w := by rintro rfl; exact nq hz
    have off := cap t nw
    rw [if_neg nq] at off
    have hpos := pr.factorization_pos_of_dvd (geo_pos _ _).ne' dq
    exact hpos.not_ge ((single_le_sum (f:=fun p => (geom p (g p)).factorization t)
      (fun _ _ => Nat.zero_le _) h).trans off)
  exact ⟨cap,cl,fun p ph e t r d => cl p ph t r (by rw [e,simpGeom]; exact d)⟩

theorem uprSq :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : w ∈ Z) (_hp : ∀ q ∈ Z, q.Prime ∧ Odd q ∧ 0 < g q)
      (_hb : 0 < b)
      (_he : b*(∏ q ∈ Z, geom q (g q)) = w*(∏ q ∈ Z, q^(2*g q))),
    w^2 ≤ b^2*(2*Z.card+1) := by
  intro geom Z w b g hw hp hb he
  have wp := (hp w hw).1.pos
  have hu : w*(∏ p ∈ Z, (p-1)) ≤ b*∏ p ∈ Z, p := by
    have hh := pressures g (S:=∅) (R:=Z) (by simp) (fun p h => (hp p h).1.one_lt)
      (fun p h => (hp p h).2.2) hb wp (by simpa [geom] using he)
    simpa using hh.1
  have hs := oddRatio Z fun q h => ⟨(hp q h).1,(hp q h).2.1⟩
  have hr : w^2 ≤ b^2*(2*Z.card+1) := by
    have hd : 0 < (∏ p ∈ Z, (p-1))^2 :=
      pow_pos (prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt)) _
    apply le_of_mul_le_mul_right _ hd
    have sq := Nat.pow_le_pow_left hu 2
    rw [mul_pow,mul_pow] at sq
    rw [mul_assoc (b^2)]
    exact sq.trans (Nat.mul_le_mul_left _ hs)
  exact hr

theorem topology :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_heavy : g q = 2)
      (_no : 3 ∉ Z)
      (_cl : ∀ p ∈ Z, g p = 1 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z)
      (_cap : ∀ j, j ≠ w → (∑ p ∈ Z, (geom p (g p)).factorization j) ≤
        if j ∈ Z then 2*g j else 0),
    let T := (Z.erase w).erase q
    (∀ p ∈ T, 5 ≤ p ∧ p%3=2) ∧
    (∀ p ∈ T, p^2+p+1 = w ∨ p^2+p+1 = q ∨ w*q ∣ p^2+p+1) ∧
    (T.filter (fun p => q ∣ p^2+p+1)).card ≤ 4 ∧
    (∀ r ∈ T, ∀ t ∈ T, ¬ t ∣ geom r (g r)) := by
  intro geom Z w q g hw hz hq ne hp simple heavy no cl cap
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  intro T
  have pw := (hp w hz).1
  have pq := (hp q hq).1
  have min (p) (h : p ∈ Z) : 5 ≤ p := by
    have nn : p ≠ 3 := by rintro rfl;exact no h
    obtain ⟨pr,⟨a,ea⟩,_⟩ := hp p h
    have := pr.two_le
    omega
  have one (p) (h : p ∈ T) : g p = 1 := by
    obtain ⟨nq,h⟩ := mem_erase.mp h
    obtain ⟨nw,m⟩ := mem_erase.mp h
    exact simple p m nw nq
  have incl : T ⊆ Z := (erase_subset _ _).trans (erase_subset _ _)
  have pm (p) (h : p ∈ T) : 5 ≤ p ∧ p%3=2 := by
    have pp := (hp p (incl h)).1
    have p5 := min p (incl h)
    have a : p%3 ≠ 1 :=
      fun e => no (cl p (incl h) (one p h) 3 Nat.prime_three (divThreeGeom e))
    have b : p%3 ≠ 0 := by
      intro b
      have := pp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero b)
      omega
    omega
  have dd (p) (h : p ∈ T) (t) (pr : Nat.Prime t) (d : t ∣ p^2+p+1) :
      t = w ∨ t = q := by
    have tz := cl p (incl h) (one p h) t pr d
    by_contra! ht
    have hh := (pm t (mem_erase.mpr ⟨ht.2,mem_erase.mpr ⟨ht.1,tz⟩⟩)).2
    have := congruence3 pr d
    omega
  refine ⟨pm,?_,?_,?_⟩
  · intro p h
    have pr := (hp p (incl h)).1
    by_cases qw : q ∣ p^2+p+1
    · by_cases ww : w ∣ p^2+p+1
      · have cp := pw.coprime_iff_not_dvd.mpr (fun d =>
          ne (((Nat.prime_dvd_prime_iff_eq pw pq).mp d).symm))
        exact .inr (.inr (cp.mul_dvd_of_dvd_of_dvd ww qw))
      · have e := Nat.eq_prime_pow_of_unique_prime_dvd (p:=q) (show p^2+p+1 ≠ 0 by omega)
          (fun {t} tpr d => (dd p h t tpr d).resolve_left (by rintro rfl;exact ww d))
        have bound := min q hq
        rw [purePrime pr pq (by omega) e,pow_one] at e
        exact .inr (.inl e)
    · have e := Nat.eq_prime_pow_of_unique_prime_dvd (p:=w) (show p^2+p+1 ≠ 0 by omega)
        (fun {t} tpr d => (dd p h t tpr d).resolve_right (by rintro rfl;exact qw d))
      rw [purePrime pr pw hw e,pow_one] at e
      exact .inl e
  · let S := T.filter fun p => q ∣ p^2+p+1
    have d := cap q ne
    rw [if_pos hq,heavy] at d
    have l : (∑ _ ∈ S, (1:ℕ)) ≤ ∑ p ∈ S, (geom p (g p)).factorization q := by
      refine sum_le_sum (fun p h => ?_)
      obtain ⟨pT,dv⟩ := mem_filter.mp h
      exact pq.factorization_pos_of_dvd (geo_pos _ _).ne' (by rw [one p pT,simpGeom];exact dv)
    rw [sum_const,smul_eq_mul,mul_one] at l
    exact l.trans ((sum_le_sum_of_subset ((filter_subset _ _).trans incl)).trans d)
  · intro r hr t ht d
    rw [one r hr,simpGeom] at d
    obtain ⟨nq,s⟩ := mem_erase.mp ht
    have nw := (mem_erase.mp s).1
    exact nq ((dd r hr t (hp t (incl ht)).1 d).resolve_left nw)

theorem belowClean :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_heavy : g q = 2)
      (_no : 3 ∉ Z) (_q7 : 7 ≤ q)
      (_hb : 0 < b)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p))),
    w < 400 := by
  intro geom Z w q b g hw hz hq ne hp simple heavy no q7 hb he
  let T := (Z.erase w).erase q
  let H : Finset ℕ := {w,q}
  have wp : w ∉ T := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have qp : q ∉ T := notMem_erase _ _
  have dt : Disjoint H T := by
    apply disjoint_left.mpr
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact wp
    · obtain rfl := mem_singleton.mp h
      exact qp
  have z1 : insert w (insert q T) = Z := by
    unfold T
    rw [insert_erase (mem_erase.mpr ⟨ne,hq⟩),insert_erase hz]
  have z2 : H ∪ T = Z := by simpa [H] using z1
  obtain ⟨cap,_,cl⟩ := supportInfo g hz hp he
  obtain ⟨pm,types,count,nos⟩ := topology g hw hz hq ne hp simple heavy no cl cap
  have price16 : w*b^16 ≤ w^16 := by
    have pp : ∀ i ∈ H ∪ T, Nat.Prime i := fun i h => (hp i (z2 ▸ h)).1
    have hg' : ∀ i ∈ H ∪ T, 0 < g i := fun i h => (hp i (z2 ▸ h)).2.2
    have le := price w (fun i => 2*g i) (fun i => geom i (g i)) H T
      (mem_insert_self _ _) dt pp
      (fun i h => geom_large (pp i h).pos (hg' i h))
      (fun i h => Nat.mul_pos (by decide) (hg' i (mem_union_left _ h)))
      (by
        intro i h
        obtain ⟨nq,h⟩ := mem_erase.mp h
        obtain ⟨nw,hi⟩ := mem_erase.mp h
        rw [simple i hi nw nq,mul_one])
      nos (b:=b) (by rw [z2];exact he)
    have et : H.erase w = {q} := by
      ext i
      simp only [H,mem_erase,mem_insert,mem_singleton]
      constructor
      · rintro ⟨a,b|b⟩
        · exact (a b).elim
        · exact b
      · rintro rfl
        exact ⟨ne,Or.inr rfl⟩
    dsimp only at le
    rw [et,prod_singleton,heavy] at le
    exact le
  have hq' := pressures g (S:=∅) (R:=Z) (by simp) (fun p h => (hp p h).1.one_lt)
    (fun p h => (hp p h).2.2) hb (hp w hz).1.pos (by simpa [geom] using he)
  exact capClean (T:=T) q7 wp qp ne.symm (fun p h => (pm p h).1) types count
    (by rw [z1];simpa using hq'.1) hb price16

theorem reachTable :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z) (_hq : q ∈ Z) (_ne : q ≠ w)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_simple : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_heavy : g q = 2)
      (_wr : w%3 = 1) (_qr : q%3 = 1) (_no : 3 ∉ Z) (_sz : Z.card ≤ 17),
    False := by
  intro geom Z w q b g hw hz hq ne hp hb bl he simple heavy wr qr no sz
  let qs : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,1723,3541,5113,8011,10303,17293,28057,30103,86143,147073]
  let T := (Z.erase w).erase q
  have above (p : ℕ) (hi : p ∈ Z) (h : p%3 = 1) : 7 ≤ p := by
    obtain ⟨pp,⟨t,ht⟩,_⟩ := hp p hi
    have := pp.two_le
    omega
  have w7 := above w hz wr
  have q7 := above q hq qr
  have ws := belowClean g hw hz hq ne hp simple heavy no q7 hb he
  have up : w^2 ≤ 35*b^2 := by
    apply le_trans (uprSq g hz hp hb he)
    rw [mul_comm 35]
    exact Nat.mul_le_mul_left _ (by omega)
  have mb : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ Z := fun p h d =>
    mandatory hz g (fun r a => (hp r a).1) he
      (Nat.mem_primeFactors.mpr ⟨h,dvd_mul_of_dvd_left d _,(Nat.mul_pos hb (hp w hz).1.pos).ne'⟩)
  obtain ⟨cap,cl',cl⟩ := supportInfo g hz hp he
  obtain ⟨pm,types,_,_⟩ := topology g hw hz hq ne hp simple heavy no cl cap
  have pick : q ∈ qs := by
    apply qChoice (hp q hq).1 w7 q7 qr ws hb bl up
    intro p pp pb pn
    have pw := (Nat.le_of_dvd hb pb).trans_lt bl
    have pz := mb p pp pb
    have pt : p ∈ T := mem_erase.mpr ⟨pn,mem_erase.mpr ⟨pw.ne,pz⟩⟩
    refine ⟨(pm p pt).1,(pm p pt).2,types p pt,?_⟩
    intro wp
    have lo := min_cost (Z:=Z) (W:={p,w})
      (by simp [insert_subset_iff,singleton_subset_iff,pz,hz]) g
      (fun r h => ⟨(hp r h).1.pos,(hp r h).2.2⟩) he
    rw [prod_insert (show p ∉ ({w} : Finset ℕ) by simp [pw.ne]),
      prod_insert (show p ∉ ({w} : Finset ℕ) by simp [pw.ne]),
      prod_singleton,prod_singleton,wp,mul_left_comm] at lo
    have hi := le_of_mul_le_mul_left lo (hp w hz).1.pos
    by_contra! ge
    have sl := Nat.mul_le_mul_right (w^2) ge
    nlinarith [Nat.mul_pos hb (show 0 < w+1 by omega)]
  apply qBlock ws wr (hp w hz).1 pick
  intro r pr d rn
  have dr : r ∣ geom q (g q) := by
    rw [heavy,show geom q 2 = q^4+q^3+q^2+q+1 by norm_num [geom,sum_range_succ];ring]
    exact d
  have rz := cl' q hq r pr dr
  have nq : r ≠ q := by rintro rfl; exact geomNondiv pr _ dr
  rcases types r (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨rn,rz⟩⟩) with h|h|h
  · exact .inl h
  · exact .inr (h ▸ dvd_refl _)
  · exact .inr ((dvd_mul_left q w).trans h)

theorem degreeOne :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w) (_ho : Odd b)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_h : defect Z w g = 1),
    w%3=1 ∧ 3 ∈ Z ∧ ∃ q ∈ Z, q ≠ w ∧ g q = 2 ∧
        (∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) ∧
        (q = 3 ∨ q = 13 ∨ q = 61 ∨ q = 97 ∨ w = 13 ∨ w = 61 ∨ w = 97) := by
  intro geom defect Z w b g hw hz hp hb bl ho he h
  let redSet (Z : Finset ℕ) (w : ℕ) :=
    (Z.erase w).filter (fun q => q%3 = 1)
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  obtain ⟨q,hq,ne,heavy,simple⟩ := singleDefect (fun p m => (hp p m).2.2) h
  obtain ⟨cap,_,cl⟩ := supportInfo g hz hp he
  have cap3 : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 2*g 3 :=
    (cap 3 hw.ne).trans (by split <;> omega)
  have wr : w%3=1 := by
    by_contra red
    have := (outsideClass g hw hz hq ne hp hb bl he simple (by omega) red cl cap3).2.2
    omega
  have h3 : 3 ∈ Z := by
    by_contra no
    have qr := otherDirection g hz hq ne hp hb bl he simple heavy wr no cl
    have bd : Z.card ≤ 8+9*defect Z w g := (extent g hw hz hp hb bl ho he).2
    exact reachTable g hw hz hq ne hp hb bl he simple heavy wr qr no (by omega)
  refine ⟨wr,h3,q,hq,ne,heavy,simple,?_⟩
  by_contra! hn
  rw [simple 3 h3 hw.ne (by omega),mul_one] at cap3
  have rc : (redSet (Z.erase q) w).card ≤ 2 := by
    apply noRedGap (G:=fun p => geom p (g p))
    · intro p m a
      obtain ⟨n,t⟩ := mem_erase.mp m
      rw [simple p t a n,simpGeom]
    · exact (sum_le_sum_of_subset (erase_subset q Z)).trans cap3
  have a := cl 3 h3 (simple 3 h3 hw.ne (by omega)) 13 (by norm_num) (by decide)
  have b' := cl 13 a (simple 13 a (by omega) (by omega)) 61 (by norm_num) (by decide)
  have d := cl 61 b' (simple 61 b' (by omega) (by omega)) 97 (by norm_num) (by decide)
  exact triple rc (mem_erase.mpr ⟨by omega,a⟩) (mem_erase.mpr ⟨by omega,b'⟩)
    (mem_erase.mpr ⟨by omega,d⟩) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide)

/- The case q = 3. For the last possible extra prime congruent to 1 modulo 3,
   its quadratic value must divide a fixed budget times a power of w.
   Check the possible divisors by taking integer square roots. -/
section Gap
theorem rootCheck :
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let badValue (w x : ℕ) : Prop :=
      let r := Nat.sqrt x
      x ≠ quad r ∨ r ∈ ({1,2,4,7,11,19} : Finset ℕ) ∨ (w ≠ 19 ∧ r = 127)
    ∀ {w : ℕ} (p : ℕ) (_h : clean w p),
    ¬ badValue w (quad p) := by
  intro quad clean badValue w p h
  have hs : Nat.sqrt (quad p) = p := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt]
      unfold clean at h
      unfold quad
      nlinarith
    · rw [Nat.le_sqrt]
      unfold quad
      nlinarith
  simp only [badValue,hs,ne_eq,not_true_eq_false,false_or,mem_insert,mem_singleton]
  unfold clean at h
  omega

theorem budget :
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let badValue (w x : ℕ) : Prop :=
      let r := Nat.sqrt x
      x ≠ quad r ∨ r ∈ ({1,2,4,7,11,19} : Finset ℕ) ∨ (w ≠ 19 ∧ r = 127)
    ∀ {w d p j N : ℕ} {U : Finset ℕ}
      (_pw : Nat.Prime w) (_h : clean w p) (_div : quad p ∣ d*w^j)
      (_up : quad p ≤ w^N)
      (_en : ∀ a : ℕ, a ∣ d → a ∈ U)
      (_tab : ∀ a ∈ U, ∀ i ∈ range (N+1), badValue w (a*w^i)),
    False := by
  intro quad clean badValue w d p j N U pw h div up en tab
  obtain ⟨a,t,ad,td,eq⟩ := Nat.dvd_mul.mp div
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow pw).mp td
  have hi : i ≤ N := by
    by_contra! gt
    have pp : 0 < quad p := by unfold quad;omega
    have le : w^i ≤ quad p := Nat.le_of_dvd pp (eq ▸ dvd_mul_left _ _)
    exact ((Nat.pow_lt_pow_iff_right pw.one_lt).mpr gt).not_ge (le.trans up)
  have reject : badValue w (quad p) := eq ▸ tab a (en _ ad) i (mem_range.mpr (by omega))
  exact rootCheck p h reject

theorem divisorsSmall {d p : ℕ} (pp : Nat.Prime p) (S : Finset ℕ)
    (ok : ∀ q : ℕ, q ∣ d → q ∈ S) (T : Finset ℕ)
    (ht : ∀ q ∈ S, q ∈ T ∧ q*p ∈ T) :
    ∀ a : ℕ, a ∣ d*p → a ∈ T := by
  intro a h
  obtain ⟨q,r,qd,rd,rfl⟩ := Nat.dvd_mul.mp h
  rcases pp.eq_one_or_self_of_dvd r rd with rfl|rfl
  · rw [mul_one]; exact (ht _ (ok q qd)).1
  · exact (ht _ (ok q qd)).2

theorem div21 : ∀ a : ℕ, a ∣ 21 → a ∈ ({1,3,7,21} : Finset ℕ) := by
  apply divisorsSmall (d:=3) (p:=7) (by norm_num) {1,3} _ _ (by decide)
  intro a h
  simpa using Nat.prime_three.eq_one_or_self_of_dvd a h

theorem divBig : ∀ a : ℕ, a ∣ 2667 → a ∈ ({1,3,7,21,127,381,889,2667} : Finset ℕ) := by
  exact divisorsSmall (d:=21) (p:=127) (by norm_num) _ div21 _ (by decide)

set_option maxHeartbeats 1800000 in
theorem gapSmall :
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    ∀ {p j : ℕ} (_h : clean 19 p) (_div : quad p ∣ 21*19^j)
      (_up : p ≤ quad 300),
    False := by
  intro quad clean p j h div up
  apply budget (w:=19) (N:=9) (by norm_num) h div _ div21 (by decide +kernel)
  apply le_trans (b:=quad (quad 300))
  · unfold quad at *
    nlinarith
  · decide

set_option maxHeartbeats 1800000 in
theorem gapBig :
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    ∀ {p j : ℕ} (_h : clean 5419 p) (_div : quad p ∣ 2667*5419^j)
      (_up : p ≤ quad 25500),
    False := by
  intro quad clean p j h div up
  apply budget (w:=5419) (N:=5) (by norm_num) h div _ divBig (by decide +kernel)
  apply le_trans (b:=quad (quad 25500))
  · unfold quad at *
    nlinarith
  · decide

theorem residualGap :
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    ∀ {w d j L : ℕ} {T : Finset ℕ}
      (_hh : ∀ p ∈ T, Nat.Prime p ∧ clean w p)
      (_hw : Nat.Prime w) (_hw3 : w ≠ 3)
      (_hd : ¬ 9 ∣ d)
      (_dv : (∏ p ∈ T, quad p) ∣ d*w^j*(∏ p ∈ T, p^2))
      (_gap : ∀ {p}, clean w p → quad p ∣ d*w^j → p ≤ quad L → False),
    ∀ p ∈ T, L < p := by
  intro quad clean w d j L T hh hw hw3 hd dv gap
  have cp : Nat.Coprime 3 (w^j*(∏ p ∈ T, p^2)) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h =>
        hw3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hw).mp h).symm)).pow_right _
    · apply Nat.Coprime.prod_right
      intro i m
      have pp := hh i m
      have le := pp.2.1
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h =>
        (show 3 ≠ i by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp.1).mp h))).pow_right _
  have uniq (r s : ℕ) (hr : r ∈ T) (hs : s ∈ T) (r3 : r%3=1) (s3 : s%3=1) : r = s := by
    by_contra ne
    have ld := prod_dvd_prod_of_subset {r,s} T quad (by
      simp [insert_subset_iff,singleton_subset_iff,hr,hs])
    rw [prod_insert (by simpa using ne : r ∉ ({s} : Finset ℕ)),prod_singleton] at ld
    have v : 9 ∣ d*w^j*(∏ p ∈ T, p^2) := dvd_trans
      (Nat.mul_dvd_mul (divThreeGeom r3) (divThreeGeom s3)) (ld.trans dv)
    rw [mul_assoc] at v
    exact hd ((cp.pow_left 2).dvd_of_dvd_mul_right v)
  have lift (p) (pm : p ∈ T) (q) (qm : q ∈ T) (d : q ∣ quad p) :
      q%3=1 ∧ q ≠ p := by
    obtain ⟨pr,hc⟩ := hh q qm
    have le := hc.1
    refine ⟨(congruence3 (p:=p) pr d).resolve_left (by omega),?_⟩
    rintro rfl
    have hn := (ZMod.natCast_eq_zero_iff _ q).mpr d
    let _ : Fact q.Prime := ⟨pr⟩
    simp [quad] at hn
  have accept (r) (hr : r ∈ T) (ub : r ≤ quad L)
      (free : ∀ q ∈ T, ¬ q ∣ quad r) : False := by
    have cop : Nat.Coprime (quad r) (∏ p ∈ T, p^2) := Nat.Coprime.prod_right fun q h =>
      ((hh q h).1.coprime_iff_not_dvd.mpr (free q h)).symm.pow_right 2
    exact gap (hh r hr).2 (cop.dvd_of_dvd_mul_right
      ((dvd_prod_of_mem quad hr).trans dv)) ub
  intro p pm
  by_contra! le
  apply accept p pm (by unfold quad; nlinarith)
  intro q qm d
  obtain ⟨qr,_⟩ := lift p pm q qm d
  have pos : 0 < quad p := by unfold quad; omega
  have up := (Nat.le_of_dvd pos d).trans (show quad p ≤ quad L by unfold quad;nlinarith)
  apply accept q qm up
  intro r rm div
  obtain ⟨rr,nq⟩ := lift q qm r rm div
  exact nq (uniq r q rm qm rr qr)

theorem redFour :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let RedOK (Z : Finset ℕ) (w : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ q ∈ T, q%3 = 1) → (T.erase w).card ≤ 4
    ∀ {Z : Finset ℕ} {w : ℕ} {g : ℕ → ℕ}
      (_es : ∀ p ∈ Z, p ≠ w → p ≠ 3 → g p = 1)
      (_cap : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 4),
    RedOK Z w := by
  intro geom RedOK Z w g es cap T sub red
  have s : T.erase w ⊆ Z := (erase_subset _ _).trans sub
  have a : (∑ _ ∈ T.erase w, (1:ℕ)) ≤ ∑ p ∈ T.erase w, (geom p (g p)).factorization 3 := by
    refine sum_le_sum (fun p h => ?_)
    have r := red p (mem_erase.mp h).2
    apply Nat.prime_three.factorization_pos_of_dvd (geo_pos _ _).ne'
    rw [es p (s h) (mem_erase.mp h).1 (by omega)]
    have e : geom p 1 = p^2+p+1 := by norm_num [geom,sum_range_succ]; ring
    change 3 ∣ geom p 1
    rw [e]
    exact divThreeGeom r
  rw [sum_const,smul_eq_mul,mul_one] at a
  exact a.trans ((sum_le_sum_of_subset s).trans cap)

theorem pathThree :
    let RedOK (Z : Finset ℕ) (w : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ q ∈ T, q%3 = 1) → (T.erase w).card ≤ 4
    let edge3 (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ 3 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    ∀ {Z : Finset ℕ} {w : ℕ} (_wr : w%3=1)
      (_h : 11 ∈ Z) (_e : edge3 Z w) (_rc : RedOK Z w),
    7 ∈ Z ∧ 19 ∈ Z ∧ (w = 19 ∨ (127 ∈ Z ∧ (w = 127 ∨ w = 5419))) := by
  intro RedOK edge3 Z w wr h e rc
  have m := e 11 h (by omega) (by decide) 7 (by norm_num) (by decide)
  have a := e 11 h (by omega) (by decide) 19 (by norm_num) (by decide)
  refine ⟨m,a,?_⟩
  by_cases h1 : w = 19
  · exact .inl h1
  have b := e 19 a (Ne.symm h1) (by decide) 127 (by norm_num) (by decide)
  refine .inr ⟨b,?_⟩
  by_contra! bad
  have c := e 127 b (by omega) (by decide) 5419 (by norm_num) (by decide)
  have d := e 5419 c (by omega) (by decide) 31 (by norm_num) (by decide)
  have f := e 5419 c (by omega) (by decide) 313 (by norm_num) (by decide)
  let T : Finset ℕ := {7,19,127,5419,31,313}
  have sz := rc T (by simp [T,insert_subset_iff,singleton_subset_iff,m,a,b,c,d,f]) (by decide)
  have cc : T.card = 6 := by decide
  by_cases y : w ∈ T
  · have := card_erase_add_one y; omega
  · rw [erase_eq_of_notMem y] at sz; omega

theorem shortChain :
    let RedOK (Z : Finset ℕ) (w : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ q ∈ T, q%3 = 1) → (T.erase w).card ≤ 4
    let edge3 (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ 3 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    ∀ {Z : Finset ℕ} {w : ℕ} (_hw : w = 19 ∨ w = 127)
      (_m : 7 ∈ Z) (_n : 19 ∈ Z) (_e : edge3 Z w) (_rc : RedOK Z w),
    (∀ p ∈ ({5,13,17,23,29,31,37,47,59,61} : Finset ℕ), p ∉ Z) ∧
      (w = 127 → 53 ∉ Z) := by
  intro RedOK edge3 Z w hw m n e rc
  have kill (T : Finset ℕ) (sub : T ⊆ Z) (red : ∀ q ∈ T, q%3 = 1) (sz : T.card = 5)
      (ne : w ∉ T) : False := by
    have le := rc T sub red
    rw [erase_eq_of_notMem ne,sz] at le
    omega
  have no31 : 31 ∉ Z := by
    intro t
    have a := e 31 t (by omega) (by decide) 331 (by norm_num) (by decide)
    have b := e 331 a (by omega) (by decide) 5233 (by norm_num) (by decide)
    have c := e 5233 b (by omega) (by decide) 42073 (by norm_num) (by decide)
    exact kill {7,31,331,5233,42073}
      (by simp [insert_subset_iff,singleton_subset_iff,m,t,a,b,c])
      (by decide) (by decide) (by simp;omega)
  have no13 : 13 ∉ Z := by
    intro t
    have a := e 13 t (by omega) (by decide) 61 (by norm_num) (by decide)
    have b := e 61 a (by omega) (by decide) 97 (by norm_num) (by decide)
    have c := e 97 b (by omega) (by decide) 3169 (by norm_num) (by decide)
    exact kill {7,13,61,97,3169}
      (by simp [insert_subset_iff,singleton_subset_iff,m,t,a,b,c])
      (by decide) (by decide) (by simp;omega)
  have no43 : 43 ∉ Z := by
    intro t
    have a := e 43 t (by omega) (by decide) 631 (by norm_num) (by decide)
    have b := e 631 a (by omega) (by decide) 307 (by norm_num) (by decide)
    have c := e 307 b (by omega) (by decide) 733 (by norm_num) (by decide)
    exact kill {7,43,631,307,733}
      (by simp [insert_subset_iff,singleton_subset_iff,m,t,a,b,c])
      (by decide) (by decide) (by simp;omega)
  have no37 : 37 ∉ Z := by
    intro t
    have a := e 37 t (by omega) (by decide) 67 (by norm_num) (by decide)
    exact no31 (e 67 a (by omega) (by decide) 31 (by norm_num) (by decide))
  constructor
  · intro p h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun t => no31 (e 5 t (by omega) (by decide) 31 (by norm_num) (by decide))
    · exact no13
    · intro t
      have a := e 17 t (by omega) (by decide) 307 (by norm_num) (by decide)
      exact no43 (e 307 a (by omega) (by decide) 43 (by norm_num) (by decide))
    · intro t
      have a := e 23 t (by omega) (by decide) 79 (by norm_num) (by decide)
      exact no43 (e 79 a (by omega) (by decide) 43 (by norm_num) (by decide))
    · exact fun t => no13 (e 29 t (by omega) (by decide) 13 (by norm_num) (by decide))
    · exact no31
    · exact no37
    · exact fun t => no37 (e 47 t (by omega) (by decide) 37 (by norm_num) (by decide))
    · intro t
      have a := e 59 t (by omega) (by decide) 3541 (by norm_num) (by decide)
      exact no37 (e 3541 a (by omega) (by decide) 37 (by norm_num) (by decide))
    · exact fun t => no13 (e 61 t (by omega) (by decide) 13 (by norm_num) (by decide))
  · rintro rfl t
    have a := e 53 t (by decide) (by decide) 409 (by norm_num) (by decide)
    have b := e 409 a (by decide) (by decide) 55897 (by norm_num) (by decide)
    have c := e 55897 b (by decide) (by decide) 937 (by norm_num) (by decide)
    exact kill {7,19,409,55897,937}
      (by simp [insert_subset_iff,singleton_subset_iff,m,n,a,b,c])
      (by decide) (by decide) (by decide)

theorem tailDiv :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {w j c d : ℕ} (_he : TailEq T w j c d),
    (∏ p ∈ T, quad p) ∣ d*w^(2*j)*(∏ p ∈ T, p^2) := by
  intro geom quad TailEq T w j c d he
  unfold TailEq at he; rw [← he]; exact dvd_mul_left _ _

theorem tailPressure :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {w j c d : ℕ} (_pw : Nat.Prime w) (_jw : 0 < j)
      (_cp : 0 < c) (_dp : 0 < d) (_wn : w ∉ T)
      (_hp : ∀ p ∈ T, Nat.Prime p) (_he : TailEq T w j c d),
    c < d ∧ d*(w-1)*(∏ p ∈ T, (p-1)) ≤ c*w*(∏ p ∈ T, p) := by
  intro geom quad TailEq T w j c d pw jw cp dp wn hp he
  unfold TailEq at he
  let g := fun p : ℕ => if p=w then j else 1
  have eq (p : ℕ) (m : p ∈ T) : g p = 1 := if_neg (by rintro rfl; exact wn m)
  have sw : (∏ p ∈ T, geom p (g p)) = ∏ p ∈ T, quad p := by
    apply prod_congr rfl
    intro p m
    rw [eq p m]
    norm_num [geom,quad,sum_range_succ]
    ring
  have tw : (∏ p ∈ T, p^(2*g p)) = ∏ p ∈ T, p^2 := by
    apply prod_congr rfl
    intro p m
    rw [eq p m,mul_one]
  have ee : c*(∏ p ∈ ({w} : Finset ℕ), geom p (g p))*(∏ p ∈ T, geom p (g p)) =
      d*(∏ p ∈ ({w} : Finset ℕ), p^(2*g p))*(∏ p ∈ T, p^(2*g p)) := by
    rw [sw,tw,prod_singleton,prod_singleton,show g w = j by simp [g]]
    exact he
  have tp := pressures g (S:={w}) (R:=T) (by simp [pw.one_lt])
    (fun p h => (hp p h).one_lt) (by intro p m;rw [eq p m];decide) cp dp ee
  have tl : (∏ p ∈ T, p^2) ≤ ∏ p ∈ T, quad p :=
    prod_le_prod' (fun p _ => by unfold quad;omega)
  have l := Nat.mul_lt_mul_of_pos_left (geom_large pw.pos jw) cp
  have pp : 0 < ∏ p ∈ T, p^2 := prod_pos (fun p h => pow_pos (hp p h).pos _)
  have r : c*w^(2*j)*(∏ p ∈ T, p^2) < d*w^(2*j)*(∏ p ∈ T, p^2) := by
    rw [← he]
    exact (Nat.mul_lt_mul_of_pos_right l pp).trans_le (Nat.mul_le_mul_left _ tl)
  exact ⟨lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right r pp.le) (Nat.zero_le _),by simpa using tp.1⟩

theorem tailLower :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {w j c d : ℕ} (_pw : Nat.Prime w) (_jw : 0 < j)
      (_cp : 0 < c) (_dp : 0 < d) (_wn : w ∉ T)
      (_hp : ∀ p ∈ T, Nat.Prime p) (_he : TailEq T w j c d)
      (_ht : T.card ≤ 13) (_min : ∀ p ∈ T, 41 ≤ p),
    c < d ∧ d*(w-1)*40 ≤ c*w*53 := by
  intro geom quad TailEq T w j c d pw jw cp dp wn hp he ht min
  obtain ⟨lt,pr⟩ := tailPressure pw jw cp dp wn hp he
  let V : Finset ℕ := Icc 41 53
  have cv : V.card = 13 := by decide
  have all (p) (h : p ∈ T) (n : p ∉ V) (q) (m : q ∈ V) : q ≤ p := by
    have := min p h
    have := mem_Icc.mp m
    simp only [V,mem_Icc] at n
    omega
  have sw := swap_bound T V (ht.trans_eq cv.symm) all (by decide)
  have ne : 0 < ∏ p ∈ V, (p-1) := by decide
  have e : (∏ p ∈ V, p)*40 = (∏ p ∈ V, (p-1))*53 := by decide
  have tp : 0 < ∏ p ∈ T, (p-1) := prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).one_lt)
  refine ⟨lt,?_⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos tp ne)
  calc
    _ = (d*(w-1)*(∏ p ∈ T, (p-1)))*((∏ p ∈ V, (p-1))*40) := by ring
    _ ≤ (c*w*(∏ p ∈ T, p))*((∏ p ∈ V, (p-1))*40) := Nat.mul_le_mul_right _ pr
    _ = c*w*((∏ p ∈ T, p)*(∏ p ∈ V, (p-1)))*40 := by ring
    _ ≤ c*w*((∏ p ∈ T, (p-1))*(∏ p ∈ V, p))*40 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sw)
    _ = c*w*53*((∏ p ∈ T, (p-1))*(∏ p ∈ V, (p-1))) := by
      linear_combination c*w*(∏ p ∈ T, (p-1))*e

theorem tailStop :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {w j c d L : ℕ} (_pw : Nat.Prime w) (_jw : 0 < j)
      (_cp : 0 < c) (_dp : 0 < d) (_wn : w ∉ T)
      (_hp : ∀ p ∈ T, Nat.Prime p ∧ clean w p) (_he : TailEq T w j c d)
      (_ht : T.card ≤ 13) (_nw : w ≠ 3) (_nd : ¬ 9 ∣ d)
      (_gap : ∀ {p}, clean w p → quad p ∣ d*w^(2*j) → p ≤ quad L → False)
      (_lo : c*w < d*(w-1)) (_hi : 13*(d*(w-1)) ≤ L*(d*(w-1)-c*w)),
    False := by
  intro geom quad clean TailEq T w j c d L pw jw cp dp wn hp he ht nw nd gap lo hi
  have s := (tailPressure pw jw cp dp wn (fun p h => (hp p h).1) he).2
  obtain ⟨p,m,_,le⟩ := small_key (T:=T) (F:=id) lo
    (fun q h => (hp q h).1.pos) s
  apply (residualGap hp pw nw nd (tailDiv he) gap p m).not_ge
  exact le.trans ((Nat.div_le_div_right (Nat.mul_le_mul_right _ ht)).trans
    ((Nat.div_le_div_right hi).trans (by
      rw [Nat.mul_div_cancel _ (Nat.sub_pos_of_lt lo)])))

theorem tail19 :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {j b : ℕ} (_jw : 0 < j) (_hb : 0 < b) (_bo : Odd b)
      (_wn : 19 ∉ T) (_hp : ∀ p ∈ T, Nat.Prime p ∧ clean 19 p)
      (_ht : T.card ≤ 13) (_min : ∀ p ∈ T, 41 ≤ p)
      (_he : TailEq T 19 j (b*19) 189),
    False := by
  intro geom quad clean TailEq T j b jw hb bo wn hp ht min he
  obtain ⟨l,u⟩ := tailLower (by norm_num) jw (by positivity) (by decide) wn
    (fun p h => (hp p h).1) he ht min
  obtain ⟨r,hr⟩ := bo
  have e : b = 9 := by omega
  have hv : TailEq T 19 j 19 21 := by
    unfold TailEq at *
    rw [e] at he
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    linear_combination he
  exact tailStop (L:=300) (by norm_num) jw (by decide) (by decide) wn hp hv ht
    (by decide) (by decide) gapSmall (by decide) (by decide)

theorem tailLarge :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {j b : ℕ} (_jw : 0 < j) (_hb : 0 < b) (_bo : Odd b)
      (_wn : 5419 ∉ T) (_hp : ∀ p ∈ T, Nat.Prime p ∧ clean 5419 p)
      (_ht : T.card ≤ 13) (_he : TailEq T 5419 j b 2667),
    False := by
  intro geom quad clean TailEq T j b jw hb bo wn hp ht he
  have pw : Nat.Prime 5419 := by norm_num
  have lt := (tailPressure pw jw hb (by decide) wn (fun p h => (hp p h).1) he).1
  obtain ⟨r,hr⟩ := bo
  exact tailStop (L:=25500) pw jw hb (by decide) wn hp he ht
    (by decide) (by decide) gapBig (by omega) (by omega)

theorem tailMid :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    ∀ {T : Finset ℕ} {j b : ℕ} (_jw : 0 < j) (_hb : 0 < b)
      (_wn : 127 ∉ T) (_hp : ∀ p ∈ T, Nat.Prime p)
      (_ht : T.card ≤ 13) (_min : ∀ p ∈ T, 41 ≤ p)
      (_fn : ∀ p ∈ ({53,59,61} : Finset ℕ), p ∉ T)
      (_he : TailEq T 127 j b 63),
    False := by
  intro geom quad TailEq T j b jw hb wn hp ht min fn he
  have pw : Nat.Prime 127 := by norm_num
  obtain ⟨l,u⟩ := tailLower pw jw hb (by decide) wn hp he ht min
  have rb : b.Coprime (∏ p ∈ T, p^2) := by
    apply Nat.Coprime.prod_right
    intro p h
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hp p h).coprime_iff_not_dvd.mpr
    intro hpb
    have lower := min p h
    have le := Nat.le_of_dvd hb hpb
    have eq : b = p := by
      obtain ⟨k,e⟩ := hpb
      by_cases t : 2 ≤ k
      · have := Nat.mul_le_mul_left p t
        omega
      interval_cases k <;> simp at e <;> omega
    have choices : ∀ x ∈ Icc 48 62, Nat.Prime x → x ∈ ({53,59,61} : Finset ℕ) := by decide
    exact fn p (choices p (mem_Icc.mpr (by omega)) (hp p h)) h
  have wb : b.Coprime (127^(2*j)) := (pw.coprime_iff_not_dvd.mpr (fun d =>
    (by omega : b < 127).not_ge (Nat.le_of_dvd hb d))).symm.pow_right _
  have div : b ∣ 63 * 127^(2*j) * ∏ p ∈ T, p^2 := by
    unfold TailEq at he
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨r,e⟩ := wb.dvd_of_dvd_mul_right (rb.dvd_of_dvd_mul_right div)
  by_cases t : 2 ≤ r
  · have := Nat.mul_le_mul_left b t
    omega
  interval_cases r <;> simp at e
  omega

theorem stripHead :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let quad (p : ℕ) := p^2+p+1
    let TailEq (T : Finset ℕ) (w j c d : ℕ) :=
      c * geom w j * (∏ p ∈ T, quad p) = d * w^(2*j) * (∏ p ∈ T, p^2)
    let knownF (p : ℕ) := if p=3 then 121 else quad p
    let knownD (p : ℕ) := if p=3 then 81 else p^2
    ∀ {Z S : Finset ℕ} {w b c d : ℕ} (g : ℕ → ℕ)
      (_hw : w ∈ Z) (_wn : w ∉ S) (_s : S ⊆ Z) (_m : 3 ∈ S)
      (_es : ∀ p ∈ Z, p ≠ w → p ≠ 3 → g p = 1) (_h3 : g 3 = 2)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_eq : c*w*(∏ p ∈ S, knownD p) = d*(∏ p ∈ S, knownF p)),
    TailEq (Z \ insert w S) w (g w) (b*c) d := by
  intro geom quad TailEq knownF knownD Z S w b c d g hw wn s m es h3 he eq
  let B := insert w S
  let T := Z \ B
  have sin : B ⊆ Z := insert_subset hw s
  have xs (p) (h : p ∈ S) : geom p (g p) = knownF p ∧ p^(2*g p) = knownD p := by
    by_cases e : p=3
    · subst p; rw [h3]; decide
    have n : p ≠ w := by rintro rfl; exact wn h
    rw [es p (s h) n e]
    simp only [knownF,knownD,if_neg e,mul_one,and_true]
    norm_num [geom,quad,sum_range_succ];ring
  have xt (p) (h : p ∈ T) : g p = 1 := by
    obtain ⟨a,u⟩ := mem_sdiff.mp h
    apply es p a
    · rintro rfl;exact u (mem_insert_self _ _)
    · rintro rfl;exact u (mem_insert_of_mem m)
  have st : (∏ p ∈ T, geom p (g p)) = ∏ p ∈ T, quad p := by
    apply prod_congr rfl
    intro p hm
    rw [xt p hm]
    norm_num [geom,quad,sum_range_succ];ring
  have dt : (∏ p ∈ T, p^(2*g p)) = ∏ p ∈ T, p^2 :=
    prod_congr rfl (by intro p h;rw [xt p h,mul_one])
  have ss : (∏ p ∈ S, geom p (g p)) = ∏ p ∈ S, knownF p :=
    prod_congr rfl (fun p h => (xs p h).1)
  have ds : (∏ p ∈ S, p^(2*g p)) = ∏ p ∈ S, knownD p :=
    prod_congr rfl (fun p h => (xs p h).2)
  rw [← prod_sdiff (f:=fun p => geom p (g p)) sin,
    ← prod_sdiff (f:=fun p => p^(2*g p)) sin,
    prod_insert wn,prod_insert wn,ss,ds,st,dt] at he
  have a : 0 < ∏ p ∈ S, knownF p := ss ▸ prod_pos (fun p _ => geo_pos p (g p))
  unfold TailEq
  apply Nat.mul_left_cancel a
  linear_combination c*he + (w^(2*g w)*(∏ p ∈ T, p^2))*eq

theorem baseData :
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    ∀ {Z S : Finset ℕ} {w : ℕ}
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p)
      (_hw : w ∈ Z) (_wn : w ∉ S) (_s : S ⊆ Z)
      (_em : ({3,7,11} : Finset ℕ) ⊆ S)
      (_en : 19 ∈ insert w S) (_er : w = 19 ∨ 127 ∈ insert w S) (_bd : Z.card ≤ 17),
    let T := Z \ insert w S
    w ∉ T ∧ (∀ p ∈ T, Nat.Prime p ∧ clean w p) ∧ T.card ≤ 13 ∧ T ⊆ Z := by
  intro clean Z S w hp hw wn s em en er bd T
  have ex (p) (m : p ∈ T) : p ∉ insert w S := (mem_sdiff.mp m).2
  have su : T ⊆ Z := sdiff_subset
  have cr := card_le_card em
  rw [show ({3,7,11} : Finset ℕ).card = 3 by decide] at cr
  refine ⟨fun h => ex w h (mem_insert_self _ _),?_,?_,su⟩
  · intro p m
    have ne := ex p m
    have a : p ∉ ({3,7,11} : Finset ℕ) := fun h => ne (mem_insert_of_mem (em h))
    have b : p ≠ 19 := by rintro rfl;exact ne en
    have d : w=19 ∨ p ≠ 127 := by
      rcases er with t|t
      · exact .inl t
      · exact .inr (by rintro rfl;exact ne t)
    obtain ⟨pr,⟨i,hi⟩⟩ := hp p (su m)
    have := pr.two_le
    simp only [mem_insert,mem_singleton] at a
    exact ⟨pr, by omega, by omega, by omega,b,d⟩
  · unfold T
    rw [card_sdiff_of_subset (insert_subset hw s),card_insert_of_notMem wn]
    omega

theorem ratios :
    let quad (p : ℕ) := p^2+p+1
    let knownF (p : ℕ) := if p=3 then 121 else quad p
    let knownD (p : ℕ) := if p=3 then 81 else p^2
    (19*19*(∏ p ∈ ({3,7,11} : Finset ℕ), knownD p) =
        189*(∏ p ∈ ({3,7,11} : Finset ℕ), knownF p)) ∧
      (1*127*(∏ p ∈ ({3,7,11,19} : Finset ℕ), knownD p) =
        63*(∏ p ∈ ({3,7,11,19} : Finset ℕ), knownF p)) ∧
      (1*5419*(∏ p ∈ ({3,7,11,19,127} : Finset ℕ), knownD p) =
        2667*(∏ p ∈ ({3,7,11,19,127} : Finset ℕ), knownF p)) := by
  intro quad knownF knownD
  decide

theorem smallSkip :
    let clean (w p : ℕ) : Prop := 5 ≤ p ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 19 ∧ (w = 19 ∨ p ≠ 127)
    let RedOK (Z : Finset ℕ) (w : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ q ∈ T, q%3 = 1) → (T.erase w).card ≤ 4
    let edge3 (Z : Finset ℕ) (w : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ 3 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    ∀ {Z T : Finset ℕ} {w : ℕ} (_hw : w = 19 ∨ w = 127)
      (_m : 7 ∈ Z) (_n : 19 ∈ Z) (_e : edge3 Z w) (_rc : RedOK Z w)
      (_sub : T ⊆ Z) (_hp : ∀ p ∈ T, Nat.Prime p ∧ clean w p),
    (∀ p ∈ T, 41 ≤ p) ∧
      (w = 127 → ∀ p ∈ ({53,59,61} : Finset ℕ), p ∉ T) := by
  intro clean RedOK edge3 Z T w hw m n e rc sub hp
  obtain ⟨ex,sp⟩ := shortChain hw m n e rc
  constructor
  · intro p h
    obtain ⟨pr,he⟩ := hp p h
    by_contra! b
    have le : ∀ x ∈ range 41, Nat.Prime x → 5 ≤ x → x ≠ 7 → x ≠ 11 → x ≠ 19 →
        x ∈ ({5,13,17,23,29,31,37,47,59,61} : Finset ℕ) := by decide
    exact ex p (le p (mem_range.mpr b) pr he.1 he.2.1 he.2.2.1 he.2.2.2.1) (sub h)
  · intro r p h pt
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact sp r (sub pt)
    · exact ex 59 (by decide) (sub pt)
    · exact ex 61 (by decide) (sub pt)

theorem rejectThree :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_wr : w%3=1) (_hz : w ∈ Z) (_h3 : 3 ∈ Z)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bo : Odd b)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_es : ∀ p ∈ Z, p ≠ w → p ≠ 3 → g p = 1) (_h : g 3 = 2)
      (_cl : ∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z)
      (_cap : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 4)
      (_bd : Z.card ≤ 17),
    False := by
  intro geom Z w b g wr hz h3 hp hb bo he es h cl cap bd
  let edge3 (Z : Finset ℕ) (w : ℕ) :=
    ∀ p ∈ Z, p ≠ w → p ≠ 3 → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
  have e : edge3 Z w := by
    intro p m a b t pr d
    apply cl p m t pr
    rw [es p m a b,show geom p 1 = p^2+p+1 by norm_num [geom,sum_range_succ];ring]
    exact d
  have h11 := cl 3 h3 11 (by norm_num) (by rw [h];decide)
  have rc := redFour es cap
  have pp : ∀ p ∈ Z, p.Prime ∧ Odd p := fun p m => ⟨(hp p m).1,(hp p m).2.1⟩
  have jw := (hp w hz).2.2
  obtain ⟨h7,h19,c⟩ := pathThree wr h11 e rc
  rcases c with rfl|⟨h127,rfl|rfl⟩
  · let S : Finset ℕ := {3,7,11}
    have s : S ⊆ Z := by simp [S,insert_subset_iff,singleton_subset_iff,h3,h7,h11]
    have t := stripHead g hz (by decide) s (by decide) es h he ratios.1
    obtain ⟨wn,p,l,su⟩ := baseData pp hz (by decide) s (by decide) (by decide) (by decide) bd
    have m := smallSkip (by decide : 19 = (19:ℕ) ∨ 19 = 127) h7 h19 e rc su p
    exact tail19 jw hb bo wn p l m.1 t
  · let S : Finset ℕ := {3,7,11,19}
    have s : S ⊆ Z := by simp [S,insert_subset_iff,singleton_subset_iff,h3,h7,h11,h19]
    have t := stripHead g hz (by decide) s (by decide) es h he ratios.2.1
    rw [mul_one] at t
    obtain ⟨wn,p,l,su⟩ := baseData pp hz (by decide) s (by decide) (by decide) (by decide) bd
    have m := smallSkip (by decide : 127 = (19:ℕ) ∨ 127 = 127) h7 h19 e rc su p
    exact tailMid jw hb wn (fun r hr => (p r hr).1) l m.1 (m.2 rfl) t
  · let S : Finset ℕ := {3,7,11,19,127}
    have s : S ⊆ Z := by simp [S,insert_subset_iff,singleton_subset_iff,h3,h7,h11,h19,h127]
    have t := stripHead g hz (by decide) s (by decide) es h he ratios.2.2
    rw [mul_one] at t
    obtain ⟨wn,p,l,_⟩ := baseData pp hz (by decide) s (by decide) (by decide) (by decide) bd
    exact tailLarge jw hb bo wn p l t

end Gap

/- For q different from 3, short chains and the valuation at 3 bound b. -/
section Other
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r88741 : Nat.Prime 88741 :=
  makeCert 88741 2 [2,2,3,3,5,17,29] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r368551 : Nat.Prime 368551 :=
  makeCert 368551 7 [2,3,3,3,3,5,5,7,13] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r732541 : Nat.Prime 732541 :=
  makeCert 732541 10 [2,2,3,5,29,421] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r292561 : Nat.Prime 292561 :=
  makeCert 292561 7 [2,2,2,2,3,5,23,53] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem r168820969 : Nat.Prime 168820969 :=
  makeCert 168820969 13 [2,2,2,3,73,167,577] (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

theorem fourBlock :
    let redFew (Z : Finset ℕ) (w q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) → (T.erase w).card ≤ 2
    ∀ {Z : Finset ℕ} {w q : ℕ} (_f : redFew Z w q)
      (T : Finset ℕ) (_s : T ⊆ Z) (_r : ∀ p ∈ T, p%3 = 1 ∧ p ≠ q) (_sz : T.card = 4),
    False := by
  intro redFew Z w q f T s r sz
  have le := f T s r
  by_cases h : w ∈ T
  · have := card_erase_add_one h; omega
  · rw [erase_eq_of_notMem h] at le; omega

theorem specials :
    let edge (Z : Finset ℕ) (w q : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    let fifth (Z : Finset ℕ) (q : ℕ) :=
      ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
    let redFew (Z : Finset ℕ) (w q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) → (T.erase w).card ≤ 2
    ∀ {Z : Finset ℕ} {w q : ℕ} (_wr : w%3=1) (_h3 : 3 ∈ Z)
      (_e : edge Z w q) (_v : fifth Z q) (_f : redFew Z w q),
    q ≠ 13 ∧ q ≠ 61 ∧ q ≠ 97 := by
  intro edge fifth redFew Z w q wr h3 e v f
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have d := v 30941 (by norm_num) (by decide)
    have a := e 30941 d (by omega) (by decide) 157 (by norm_num) (by decide)
    have b := e 30941 d (by omega) (by decide) 433 (by norm_num) (by decide)
    have c := e 30941 d (by omega) (by decide) 14083 (by norm_num) (by decide)
    by_cases h : 157 = w
    · have m := e 433 b (by omega) (by decide) 37 (by norm_num) (by decide)
      exact fourBlock f {157,433,14083,37}
        (by simp [insert_subset_iff,singleton_subset_iff,a,b,c,m]) (by decide) (by decide)
    · have m := e 157 a h (by decide) 8269 (by norm_num) (by decide)
      exact fourBlock f {157,433,14083,8269}
        (by simp [insert_subset_iff,singleton_subset_iff,a,b,c,m]) (by decide) (by decide)
  · rintro rfl
    have a := e 3 h3 (by omega) (by decide) 13 (by norm_num) (by decide)
    have b := e 5 (v 5 (by norm_num) (by decide)) (by omega) (by decide) 31 (by norm_num) (by decide)
    have c := e 131 (v 131 (by norm_num) (by decide)) (by omega) (by decide) 17293 (by norm_num) (by decide)
    have m := e 21491 (v 21491 (by norm_num) (by decide)) (by omega) (by decide) 421 (by norm_num) (by decide)
    exact fourBlock f {13,31,17293,421}
      (by simp [insert_subset_iff,singleton_subset_iff,a,b,c,m]) (by decide) (by decide)
  · rintro rfl
    have a := e 3 h3 (by omega) (by decide) 13 (by norm_num) (by decide)
    have b := v 31 (by norm_num) (by decide)
    have d := v 11 (by norm_num) (by decide)
    have c := e 11 d (by omega) (by decide) 7 (by norm_num) (by decide)
    have m := e 11 d (by omega) (by decide) 19 (by norm_num) (by decide)
    exact fourBlock f {13,31,7,19}
      (by simp [insert_subset_iff,singleton_subset_iff,a,b,c,m]) (by decide) (by decide)

theorem deny7 :
    let edge (Z : Finset ℕ) (w q : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    let fifth (Z : Finset ℕ) (q : ℕ) :=
      ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
    let stripe (Z : Finset ℕ) (q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) →
        T.card = 3 → (∀ p ∈ T, p ≠ 13 ∧ p ≠ 61 ∧ p ≠ 97) → False
    ∀ {Z : Finset ℕ} {w q : ℕ} (_hs : w = 13 ∨ w = 61 ∨ w = 97)
      (_e : edge Z w q) (_v : fifth Z q) (_s : stripe Z q),
    q ≠ 19 ∧ q ≠ 127 ∧ 7 ∉ Z := by
  intro edge fifth stripe Z w q hs e v s
  have g : q ≠ 19 := by
    rintro rfl
    have a := v 151 (by norm_num) (by decide)
    have b := e 151 a (by omega) (by decide) 7 (by norm_num) (by decide)
    have c := e 151 a (by omega) (by decide) 1093 (by norm_num) (by decide)
    exact s {151,7,1093} (by simp [insert_subset_iff,singleton_subset_iff,a,b,c])
      (by decide) (by decide) (by decide)
  have h : q ≠ 127 := by
    rintro rfl
    have t := v 262209281 r262209281 (by decide)
    have a := e 262209281 t (by omega) (by decide) 1231 (by norm_num) (by decide)
    have b := e 1231 a (by omega) (by decide) 37 (by norm_num) (by decide)
    have c := e 1231 a (by omega) (by decide) 1051 (by norm_num) (by decide)
    exact s {1231,37,1051} (by simp [insert_subset_iff,singleton_subset_iff,a,b,c])
      (by decide) (by decide) (by decide)
  refine ⟨g,h,?_⟩
  intro a
  by_cases z : q = 7
  · subst q
    have t := v 2801 (by norm_num) (by decide)
    have b := e 2801 t (by omega) (by decide) 37 (by norm_num) (by decide)
    have c := e 2801 t (by omega) (by decide) 43 (by norm_num) (by decide)
    have d := e 2801 t (by omega) (by decide) 4933 (by norm_num) (by decide)
    exact s {37,43,4933} (by simp [insert_subset_iff,singleton_subset_iff,b,c,d])
      (by decide) (by decide) (by decide)
  have b := e 7 a (by omega) (by omega) 19 (by norm_num) (by decide)
  have c := e 19 b (by omega) (by omega) 127 (by norm_num) (by decide)
  exact s {7,19,127} (by simp [insert_subset_iff,singleton_subset_iff,a,b,c])
    (by simp only [mem_insert,mem_singleton];intro p hp;omega) (by decide) (by decide)

theorem noEasy :
    let edge (Z : Finset ℕ) (w q : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    let fifth (Z : Finset ℕ) (q : ℕ) :=
      ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
    let stripe (Z : Finset ℕ) (q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) →
        T.card = 3 → (∀ p ∈ T, p ≠ 13 ∧ p ≠ 61 ∧ p ≠ 97) → False
    ∀ {Z : Finset ℕ} {w q : ℕ} (_hs : w = 13 ∨ w = 61 ∨ w = 97)
      (_e : edge Z w q) (_v : fifth Z q) (_s : stripe Z q) (_no7 : 7 ∉ Z),
    11 ∉ Z ∧ 31 ∉ Z ∧ 37 ∉ Z ∧ 5 ∉ Z := by
  intro edge fifth stripe Z w q hs e v s no7
  have no11 : 11 ∉ Z := by
    intro a
    by_cases q11 : q = 11
    · subst q
      have b := v 5 (by norm_num) (by decide)
      have c := e 5 b (by omega) (by decide) 31 (by norm_num) (by decide)
      have d := e 31 c (by omega) (by decide) 331 (by norm_num) (by decide)
      exact no7 (e 331 d (by omega) (by decide) 7 (by norm_num) (by decide))
    exact no7 (e 11 a (by omega) (by omega) 7 (by norm_num) (by decide))
  have no31 : 31 ∉ Z := by
    intro a
    by_cases q31 : q = 31
    · subst q
      exact no11 (v 11 (by norm_num) (by decide))
    have b := e 31 a (by omega) (by omega) 331 (by norm_num) (by decide)
    by_cases q3 : q = 331
    · subst q
      have c := v 37861 (by norm_num) (by decide)
      have d := v 63601 (by norm_num) (by decide)
      exact s {31,37861,63601} (by simp [insert_subset_iff,singleton_subset_iff,a,c,d])
        (by decide) (by decide) (by decide)
    exact no7 (e 331 b (by omega) (by omega) 7 (by norm_num) (by decide))
  refine ⟨no11,no31,?_,?_⟩
  · intro a
    by_cases h : q = 37
    · subst q
      exact no11 (v 11 (by norm_num) (by decide))
    exact no7 (e 37 a (by omega) (by omega) 7 (by norm_num) (by decide))
  · intro a
    by_cases h : q = 5
    · subst q
      exact no11 (v 11 (by norm_num) (by decide))
    exact no31 (e 5 a (by omega) (by omega) 31 (by norm_num) (by decide))

theorem noSeventeen :
    let edge (Z : Finset ℕ) (w q : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    let fifth (Z : Finset ℕ) (q : ℕ) :=
      ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
    let stripe (Z : Finset ℕ) (q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) →
        T.card = 3 → (∀ p ∈ T, p ≠ 13 ∧ p ≠ 61 ∧ p ≠ 97) → False
    ∀ {Z : Finset ℕ} {w q : ℕ} (_hs : w = 13 ∨ w = 61 ∨ w = 97)
      (_e : edge Z w q) (_v : fifth Z q) (_s : stripe Z q) (_no7 : 7 ∉ Z),
    17 ∉ Z := by
  intro edge fifth stripe Z w q hs e v s no7 a
  by_cases h : q = 17
  · subst q
    have b := v 88741 r88741 (by decide)
    exact no7 (e 88741 b (by omega) (by decide) 7 (by norm_num) (by decide))
  have b := e 17 a (by omega) (by omega) 307 (by norm_num) (by decide)
  by_cases h3 : q = 307
  · subst q
    have c := v 1051 (by norm_num) (by decide)
    have d := v 1621 (by norm_num) (by decide)
    have j := e 1051 c (by omega) (by decide) 368551 r368551 (by decide)
    exact s {1051,1621,368551} (by simp [insert_subset_iff,singleton_subset_iff,c,d,j])
      (by decide) (by decide) (by decide)
  have c := e 307 b (by omega) (by omega) 43 (by norm_num) (by decide)
  have d := e 307 b (by omega) (by omega) 733 (by norm_num) (by decide)
  by_cases h4 : q = 43
  · subst q
    have j := e 733 d (by omega) (by decide) 19 (by norm_num) (by decide)
    exact s {307,733,19} (by simp [insert_subset_iff,singleton_subset_iff,b,d,j])
      (by decide) (by decide) (by decide)
  by_cases h7 : q = 733
  · subst q
    have j := e 43 c (by omega) (by decide) 631 (by norm_num) (by decide)
    exact s {307,43,631} (by simp [insert_subset_iff,singleton_subset_iff,b,c,j])
      (by decide) (by decide) (by decide)
  exact s {307,43,733} (by simp [insert_subset_iff,singleton_subset_iff,b,c,d])
    (by simp only [mem_insert,mem_singleton];intro p hp;omega) (by decide) (by decide)

theorem allExcluded :
    let edge (Z : Finset ℕ) (w q : ℕ) :=
      ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
    let fifth (Z : Finset ℕ) (q : ℕ) :=
      ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
    let redFew (Z : Finset ℕ) (w q : ℕ) :=
      ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) → (T.erase w).card ≤ 2
    let ExList : Finset ℕ := {5,7,11,17,23,29,31,37,47,53,59}
    ∀ {Z : Finset ℕ} {w q : ℕ} (_hs : w = 13 ∨ w = 61 ∨ w = 97)
      (_e : edge Z w q) (_v : fifth Z q) (_f : redFew Z w q),
    q ≠ 19 ∧ (∀ p ∈ ExList, p ∉ Z) := by
  intro edge fifth redFew ExList Z w q hs e v f
  let stripe (Z : Finset ℕ) (q : ℕ) :=
    ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) →
      T.card = 3 → (∀ p ∈ T, p ≠ 13 ∧ p ≠ 61 ∧ p ≠ 97) → False
  have s : stripe Z q := by
    intro T sub r sz good
    have le := f T sub r
    have n : w ∉ T := fun t => by have := good w t;omega
    rw [erase_eq_of_notMem n,sz] at le
    omega
  obtain ⟨n19,_,n7⟩ := deny7 hs e v s
  obtain ⟨n11,n31,n37,n5⟩ := noEasy hs e v s n7
  refine ⟨n19,?_⟩
  intro p m
  simp only [ExList,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n5
  · exact n7
  · exact n11
  · exact noSeventeen hs e v s n7
  · intro a
    by_cases h : q = 23
    · subst q
      have b := v 292561 r292561 (by decide)
      have c := e 292561 b (by omega) (by decide) 168820969 r168820969 (by decide)
      exact n7 (e 168820969 c (by omega) (by decide) 7 (by norm_num) (by decide))
    exact n7 (e 23 a (by omega) (by omega) 7 (by norm_num) (by decide))
  · intro a
    by_cases h : q = 29
    · subst q
      have b := v 732541 r732541 (by decide)
      have c := e 732541 b (by omega) (by decide) 43 (by norm_num) (by decide)
      have d := e 732541 b (by omega) (by decide) 271 (by norm_num) (by decide)
      exact s {732541,43,271} (by simp [insert_subset_iff,singleton_subset_iff,b,c,d])
        (by decide) (by decide) (by decide)
    have b := e 29 a (by omega) (by omega) 67 (by norm_num) (by decide)
    by_cases h2 : q = 67
    · subst q
      have c := v 26881 (by norm_num) (by decide)
      have d := e 26881 c (by omega) (by decide) 43 (by norm_num) (by decide)
      have j := e 43 d (by omega) (by decide) 631 (by norm_num) (by decide)
      exact s {26881,43,631} (by simp [insert_subset_iff,singleton_subset_iff,c,d,j])
        (by decide) (by decide) (by decide)
    exact n7 (e 67 b (by omega) (by omega) 7 (by norm_num) (by decide))
  · exact n31
  · exact n37
  · intro a
    by_cases h : q = 47
    · subst q; exact n11 (v 11 (by norm_num) (by decide))
    exact n37 (e 47 a (by omega) (by omega) 37 (by norm_num) (by decide))
  · intro a
    by_cases h : q = 53
    · subst q; exact n11 (v 11 (by norm_num) (by decide))
    exact n7 (e 53 a (by omega) (by omega) 7 (by norm_num) (by decide))
  · intro a
    by_cases h : q = 59
    · subst q; exact n11 (v 11 (by norm_num) (by decide))
    have b := e 59 a (by omega) (by omega) 3541 (by norm_num) (by decide)
    by_cases t : q = 3541
    · subst q; exact n5 (v 5 (by norm_num) (by decide))
    exact n37 (e 3541 b (by omega) (by omega) 37 (by norm_num) (by decide))

set_option maxHeartbeats 2000000 in
theorem expandedUpper :
    let ExList : Finset ℕ := {5,7,11,17,23,29,31,37,47,53,59}
    ∀ (Z : Finset ℕ) {w b : ℕ} (_hz : Z.card ≤ 17)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p)
      (_bad : ∀ p ∈ ExList, p ∉ Z)
      (_ub : w*(∏ p ∈ Z, (p-1)) ≤ b*∏ p ∈ Z, p),
    10*w ≤ 21*b := by
  intro ExList Z w b hz hp bad ub
  let T : Finset ℕ := {3,13,19,41,43,61,67,71,73,79,83,89,97,101,103,107,109}
  have ct : T.card = 17 := by decide
  have mon : ∀ p ∈ Z, p ∉ T → ∀ q ∈ T, q ≤ p := by
    intro p hm pn q hq
    have ubq : q ≤ 109 := by simp [T] at hq; omega
    by_cases big : 109 ≤ p
    · exact ubq.trans big
    have hsmall : ∀ a ∈ range 109, Nat.Prime a → Odd a → a ∈ T ∨
        a ∈ ExList := by decide +kernel
    exact False.elim (bad p ((hsmall p (mem_range.mpr (by omega))
      (hp p hm).1 (hp p hm).2).resolve_left pn) hm)
  have hi := swap_bound Z T (hz.trans_eq ct.symm) mon (by decide)
  have hn : (∏ p ∈ T, p) = 190060630446529664336440896087 := by decide
  have hd : (∏ p ∈ T, (p-1)) = 91392572869479582872371200000 := by decide
  rw [hn,hd] at hi
  have pd : 0 < ∏ p ∈ Z, (p-1) :=
    prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt)
  apply le_of_mul_le_mul_right _ pd
  nlinarith only [Nat.mul_le_mul_right 91392572869479582872371200000 ub,Nat.mul_le_mul_left b hi,
    Nat.zero_le (b * (∏ p ∈ Z, (p-1)))]

theorem rejectOther :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {Z : Finset ℕ} {w q b : ℕ} (g : ℕ → ℕ)
      (_wr : w%3=1) (_hz : w ∈ Z) (_h3 : 3 ∈ Z) (_hq : q ∈ Z) (_nq : q ≠ 3)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bo : Odd b)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p)))
      (_es : ∀ p ∈ Z, p ≠ w → p ≠ q → g p = 1) (_h : g q = 2)
      (_cl : ∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z)
      (_cap : (∑ p ∈ Z, (geom p (g p)).factorization 3) ≤ 2)
      (_bd : Z.card ≤ 17)
      (_split : q = 3 ∨ q = 13 ∨ q = 61 ∨ q = 97 ∨ w = 13 ∨ w = 61 ∨ w = 97),
    False := by
  intro geom Z w q b g wr hz h3 hq nq hp hb bo he es h cl cap bd split
  let edge (Z : Finset ℕ) (w q : ℕ) :=
    ∀ p ∈ Z, p ≠ w → p ≠ q → ∀ t : ℕ, t.Prime → t ∣ p^2+p+1 → t ∈ Z
  let fifth (Z : Finset ℕ) (q : ℕ) :=
    ∀ t : ℕ, t.Prime → t ∣ q^4+q^3+q^2+q+1 → t ∈ Z
  let redFew (Z : Finset ℕ) (w q : ℕ) :=
    ∀ T : Finset ℕ, T ⊆ Z → (∀ p ∈ T, p%3 = 1 ∧ p ≠ q) → (T.erase w).card ≤ 2
  let ExList : Finset ℕ := {5,7,11,17,23,29,31,37,47,53,59}
  have sg (p : ℕ) : geom p 1 = p^2+p+1 := by norm_num [geom,sum_range_succ];ring
  have e : edge Z w q := by
    intro p m a b t pr d
    apply cl p m t pr
    rw [es p m a b,sg]
    exact d
  have v : fifth Z q := by
    intro t pr d
    apply cl q hq t pr
    rw [h,show geom q 2 = q^4+q^3+q^2+q+1 by norm_num [geom,sum_range_succ];ring]
    exact d
  have f : redFew Z w q := by
    intro T sub red
    have i : T.erase w ⊆ Z := (erase_subset _ _).trans sub
    have a : (∑ _ ∈ T.erase w, (1:ℕ)) ≤ ∑ p ∈ T.erase w, (geom p (g p)).factorization 3 := by
      refine sum_le_sum (fun p m => ?_)
      obtain ⟨r,n⟩ := red p (mem_erase.mp m).2
      apply Nat.prime_three.factorization_pos_of_dvd (geo_pos _ _).ne'
      change 3 ∣ geom p (g p)
      rw [es p (i m) (mem_erase.mp m).1 n,sg]
      exact divThreeGeom r
    rw [sum_const,smul_eq_mul,mul_one] at a
    exact a.trans ((sum_le_sum_of_subset i).trans cap)
  have nn := specials wr h3 e v f
  have hs : w = 13 ∨ w = 61 ∨ w = 97 := by omega
  obtain ⟨n19,ex⟩ := allExcluded hs e v f
  have a := e 3 h3 (by omega) (by omega) 13 (by norm_num) (by decide)
  apply smallOdds hs h3 hz bo a
  · rintro rfl
    have d := e 13 a (by decide) (by omega) 61 (by norm_num) (by decide)
    refine ⟨d,ex 17 (by decide),?_⟩
    intro r
    have le := f {13,61,19} (by simp [insert_subset_iff,singleton_subset_iff,a,d,r])
      (by simp only [mem_insert,mem_singleton]; intro i hi;omega)
    exact (by decide : ¬ (({13,61,19} : Finset ℕ).erase 97).card ≤ 2) le
  · intro p m
    exact ex p ((by decide : ({5,7,11,31,37,47,53,59} : Finset ℕ) ⊆ ExList) m)
  · intro p pr d
    exact mandatory hz g (fun r h => (hp r h).1) he
      (Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_left d _,(Nat.mul_pos hb (hp w hz).1.pos).ne'⟩)
  · apply expandedUpper Z bd (fun p m => ⟨(hp p m).1,(hp p m).2.1⟩) ex
    have ht := pressures g (S:=∅) (R:=Z) (by simp) (fun p m => (hp p m).1.one_lt)
      (fun p m => (hp p m).2.2) hb (hp w hz).1.pos (by simpa [geom] using he)
    simpa using ht.1
  · exact fun T s => min_cost s g (fun p m => ⟨(hp p m).1.pos,(hp p m).2.2⟩) he

end Other

theorem degreeTwo :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let defect (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) : ℕ := ∑ p ∈ Z.erase w, (g p - 1)
    ∀ {Z : Finset ℕ} {w b : ℕ} (g : ℕ → ℕ)
      (_hw : 3 < w) (_hz : w ∈ Z)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w) (_bo : Odd b)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*(∏ p ∈ Z, p^(2*g p))),
    2 ≤ defect Z w g ∧ Z.card ≤ 8+9*defect Z w g := by
  intro geom defect Z w b g hw hz hp hb bl bo he
  obtain ⟨ge,sz⟩ := extent g hw hz hp hb bl bo he
  change 1 ≤ defect Z w g at ge
  change Z.card ≤ 8+9*defect Z w g at sz
  refine ⟨?_,sz⟩
  by_contra! lt
  have one : defect Z w g = 1 := by omega
  have card : Z.card ≤ 17 := by omega
  obtain ⟨wr,h3,q,hq,_,hq2,es,cases⟩ := degreeOne g hw hz hp hb bl bo he one
  obtain ⟨cap,cl,_⟩ := supportInfo g hz hp he
  have cap3 := cap 3 hw.ne
  rw [if_pos h3] at cap3
  by_cases eq : q = 3
  · subst q
    rw [hq2] at cap3
    exact rejectThree g wr hz h3 hp hb bo he es hq2 cl cap3 card
  rw [es 3 h3 hw.ne (Ne.symm eq),mul_one] at cap3
  exact rejectOther g wr hz h3 hq eq hp hb bo he es hq2 cl cap3 card cases

/- Minimize the support containing w subject to the divisibility condition.
   Every nonempty proper subset then supplies a prime outside itself.
   This gives the deterministic reconstruction in each of the two cases. -/
section Forced
theorem chooseCore :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z : Finset ℕ}
      (_hw : w ∈ Z) (_h : (parts w g Z).1 ∣ (parts w g Z).2),
    ∃ Y ⊆ Z, indivisible w g Y := by
  intro geom parts indivisible w g Z hw h
  let A := Z.powerset.filter (fun U => w ∈ U ∧ (parts w g U).1 ∣ (parts w g U).2)
  have z : Z ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl Z),hw,h⟩
  obtain ⟨Y,m,mn⟩ := exists_min_image A Finset.card ⟨Z,z⟩
  obtain ⟨hy,wy,dy⟩ := mem_filter.mp m
  have yz := mem_powerset.mp hy
  exact ⟨Y,yz,wy,dy,fun U sub wu du =>
    mn U (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans yz),wu,du⟩)⟩

theorem productSupport :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {U : Finset ℕ} {g : ℕ → ℕ}
      (_hp : ∀ p ∈ U, Nat.Prime p ∧ 0 < g p),
    (rawPair g U).2.primeFactors = U := by
  intro geom rawPair U g hp
  dsimp only [rawPair]
  have ne : 0 < ∏ p ∈ U, p^(2*g p) := prod_pos fun p h => pow_pos (hp p h).1.pos _
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨pr,d,_⟩
    obtain ⟨p,m,h⟩ := (pr.prime.dvd_finsetProd_iff (fun p => p^(2*g p))).mp d
    exact ((Nat.prime_dvd_prime_iff_eq pr (hp p m).1).mp (pr.dvd_of_dvd_pow h)).symm ▸ m
  · intro h
    have a := (hp q h).2
    exact ⟨(hp q h).1, (dvd_pow_self q (by omega : 2*g q ≠ 0)).trans
      (dvd_prod_of_mem _ h),ne.ne'⟩

theorem mustGrow :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    let pending (z : ℕ × ℕ) := z.1.primeFactors \ z.2.primeFactors
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z U : Finset ℕ}
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ 0 < g p)
      (_c : indivisible w g Z) (_ht : U.Nonempty) (_s : U ⊆ Z)
      (_lt : U.card < Z.card)
      (_big : (rawPair g U).2 < (rawPair g U).1),
    (pending (rawPair g U)).Nonempty ∧ pending (rawPair g U) ⊆ Z \ U := by
  intro geom parts indivisible rawPair pending w g Z U hp c ht s lt big
  let N := (rawPair g U).1
  let D := (rawPair g U).2
  let R := ∏ p ∈ Z \ U, p^(2*g p)
  have nm : 0 < N := prod_pos (fun p _ => geo_pos p (g p))
  have hd : N ∣ w*D*R := by
    have dv : N ∣ (parts w g Z).1 :=
      prod_dvd_prod_of_subset U Z (fun p => geom p (g p)) s
    dsimp only [D,R,rawPair]
    rw [mul_assoc,mul_comm (∏ q ∈ U, q^(2*g q)),prod_sdiff s]
    exact dv.trans c.2.1
  have idD : D.primeFactors = U := productSupport fun p h => hp p (s h)
  have sub : N.primeFactors ⊆ Z := by
    intro q m
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp m
    have t : q ∣ (parts w g Z).2 := (d.trans (prod_dvd_prod_of_subset U Z
      (fun p => geom p (g p)) s)).trans c.2.1
    rcases pr.dvd_mul.mp t with a|a
    · exact ((Nat.prime_dvd_prime_iff_eq pr (hp w c.1).1).mp a).symm ▸ c.1
    · rw [← productSupport hp]
      exact Nat.mem_primeFactors.mpr ⟨pr,a,(prod_pos (fun p h =>
        pow_pos (hp p h).1.pos (2*g p))).ne'⟩
  change (N.primeFactors \ D.primeFactors).Nonempty ∧ N.primeFactors \ D.primeFactors ⊆ Z \ U
  rw [idD]
  refine ⟨?_,fun q h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩⟩
  by_contra hh
  have inside (p : ℕ) (pr : Nat.Prime p) (d : p ∣ N) : p ∈ U := by
    by_contra n
    exact hh ⟨p,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,d,nm.ne'⟩,n⟩⟩
  have cp : N.Coprime R := by
    apply Nat.Coprime.prod_right
    intro q m
    have pp := (hp q (mem_sdiff.mp m).1).1
    exact (pp.coprime_iff_not_dvd.mpr (fun d => (mem_sdiff.mp m).2
      (inside q pp d))).symm.pow_right _
  have d := cp.dvd_of_dvd_mul_right hd
  by_cases h : w ∈ U
  · exact lt.not_ge (c.2.2 U s h d)
  have cop := ((hp w c.1).1.coprime_iff_not_dvd.mpr
    (fun k => h (inside w (hp w c.1).1 k))).symm
  have dp : 0 < D := prod_pos fun p h => pow_pos (hp p (s h)).1.pos _
  exact big.not_ge (Nat.le_of_dvd dp (cop.dvd_of_dvd_mul_left d))

theorem rooted :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    let pending (z : ℕ × ℕ) := z.1.primeFactors \ z.2.primeFactors
    let visit (z : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
      if h : (pending z).Nonempty then
        let p := (pending z).min' h
        (z.1 * geom p e, z.2 * p^(2*e))
      else z
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z : Finset ℕ}
      (_hp : ∀ q ∈ Z, Nat.Prime q ∧ 0 < g q) (_closed : indivisible w g Z)
      (_gt : ∀ U : Finset ℕ, U.Nonempty → U ⊆ Z → (rawPair g U).2 < (rawPair g U).1)
      (U : Finset ℕ) (_sub : U ⊆ Z) (_hu : U.Nonempty),
    ∃ es : List ℕ, es.foldl visit (rawPair g U) = rawPair g Z ∧
        (∀ e ∈ es, 0 < e) ∧ es.length = (Z \ U).card ∧
        (es.map (fun e => e-1)).sum = ∑ q ∈ Z \ U, (g q-1) := by
  intro geom parts indivisible rawPair pending visit w g Z hp closed gt U sub hu
  suffices ∀ n, (Z \ U).card = n →
      ∃ es : List ℕ, es.foldl visit (rawPair g U) = rawPair g Z ∧
        (∀ e ∈ es, 0 < e) ∧ es.length = (Z \ U).card ∧
        (es.map (fun e => e-1)).sum = ∑ q ∈ Z \ U, (g q-1) from this _ rfl
  intro n
  induction n generalizing U with
  | zero =>
    intro eq
    rw [card_sdiff_of_subset sub] at eq
    obtain rfl := eq_of_subset_of_card_le sub (by omega)
    exact ⟨[],by simp⟩
  | succ n ih =>
    intro eq
    have lt : U.card < Z.card := by rw [card_sdiff_of_subset sub] at eq;omega
    obtain ⟨pe,ps⟩ := mustGrow hp closed hu sub lt (gt U hu sub)
    let p := (pending (rawPair g U)).min' pe
    have pm : p ∈ Z \ U := ps (min'_mem _ pe)
    have pn : p ∉ U := (mem_sdiff.mp pm).2
    have pz : p ∈ Z := (mem_sdiff.mp pm).1
    have cc : ((Z \ U).erase p).card + 1 = (Z \ U).card := card_erase_add_one pm
    have ss : insert p U ⊆ Z := insert_subset pz sub
    obtain ⟨es,fe,po,ln,su⟩ :=
      ih (insert p U) ss (insert_nonempty _ _) (by rw [sdiff_insert];omega)
    rw [sdiff_insert] at ln su
    have fi : visit (rawPair g U) (g p) = rawPair g (insert p U) := by
      unfold visit
      rw [dif_pos pe]
      change ((rawPair g U).1 * geom p (g p), (rawPair g U).2 * p^(2*g p)) =
        rawPair g (insert p U)
      dsimp only [rawPair]
      rw [prod_insert pn,prod_insert pn,mul_comm _ (geom p (g p)),
        mul_comm (∏ q ∈ U, q^(2*g q))]
    refine ⟨g p :: es, by rw [List.foldl_cons,fi,fe], ?_, ?_, ?_⟩
    · intro e m
      rcases List.mem_cons.mp m with rfl|t
      · exact (hp p pz).2
      · exact po e t
    · rw [List.length_cons,ln,cc]
    · rw [List.map_cons,List.sum_cons,su]
      exact (Z \ U).add_sum_erase (fun q => g q-1) pm

theorem capProduct :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z : Finset ℕ}
      (_hp : ∀ q ∈ Z, Nat.Prime q ∧ 0 < g q) (_closed : indivisible w g Z)
      (_gt : ∀ U : Finset ℕ, U.Nonempty → U ⊆ Z → (rawPair g U).2 < (rawPair g U).1)
      (U : Finset ℕ) (_sub : U ⊆ Z) (_hu : U.Nonempty),
    (rawPair g Z).1 ≤ (rawPair g U).1 ^ (∏ p ∈ Z \ U, (2*g p+2)) := by
  intro geom parts indivisible rawPair w g Z hp closed gt U sub hu
  suffices ∀ n, (Z \ U).card = n →
      (rawPair g Z).1 ≤ (rawPair g U).1 ^ (∏ p ∈ Z \ U, (2*g p+2)) from this _ rfl
  intro n
  induction n generalizing U with
  | zero =>
    intro eq
    rw [card_sdiff_of_subset sub] at eq
    obtain rfl := eq_of_subset_of_card_le sub (by omega)
    simp
  | succ n ih =>
    intro eq
    have lt : U.card < Z.card := by rw [card_sdiff_of_subset sub] at eq;omega
    obtain ⟨⟨p,pp⟩,ps⟩ := mustGrow hp closed hu sub lt (gt U hu sub)
    have pm : p ∈ Z \ U := ps pp
    have pn : p ∉ U := (mem_sdiff.mp pm).2
    have pz : p ∈ Z := (mem_sdiff.mp pm).1
    have cc := card_erase_add_one pm
    have ss : insert p U ⊆ Z := insert_subset pz sub
    have l := ih (insert p U) ss (insert_nonempty _ _) (by rw [sdiff_insert];omega)
    have pv : p ≤ (rawPair g U).1 := Nat.le_of_dvd
      (prod_pos fun p _ => geo_pos p (g p)) (Nat.mem_primeFactors.mp (mem_sdiff.mp pp).1).2.1
    have up := (geo_lt (hp p pz).1.one_lt (g p)).le.trans
      (Nat.pow_le_pow_left pv (2*g p+1))
    rw [sdiff_insert] at l
    rw [← (Z \ U).mul_prod_erase (fun p => 2*g p+2) pm,pow_mul]
    apply l.trans
    apply Nat.pow_le_pow_left
    rw [show 2*g p+2 = (2*g p+1)+1 by omega,pow_succ]
    dsimp only [rawPair]
    rw [prod_insert pn]
    exact Nat.mul_le_mul_right _ up

-- Quotient argument as in @MonMothma1ABY's balance in the parent reduction.
theorem coreEq :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z : Finset ℕ}
      (_hp : ∀ q ∈ Z, Nat.Prime q ∧ Odd q ∧ 0 < g q) (_h : indivisible w g Z),
    ∃ b : ℕ, 0 < b ∧ b < w ∧ Odd b ∧
        b*(∏ p ∈ Z, geom p (g p)) = w*∏ p ∈ Z, p^(2*g p) := by
  intro geom parts indivisible w g Z hp h
  let D := ∏ p ∈ Z, geom p (g p)
  let R := ∏ p ∈ Z, p^(2*g p)
  have ho : Odd (w * R) := (hp w h.1).2.1.mul (odd_multiply
    (fun p => p^(2*g p)) Z (fun p m => (hp p m).2.1.pow))
  obtain ⟨b,hb⟩ := h.2.1
  have eq : b*D = w*R := (mul_comm b D).trans hb.symm
  have ob : Odd b := ho.of_dvd_nat ⟨D,eq.symm⟩
  have pb : 0 < b := by obtain ⟨_,e⟩ := ob; omega
  have up : R < D := prod_lt_prod_of_nonempty (fun p m => pow_pos (hp p m).1.pos _)
    (fun p m => geom_large (hp p m).1.pos (hp p m).2.2) ⟨w,h.1⟩
  exact ⟨b,pb,lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left up pb).trans_eq eq)
    (Nat.zero_le R),ob,eq⟩

theorem chooseSide :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {w c d : ℕ} {g : ℕ → ℕ} {T : Finset ℕ}
      (_hw : 1 < w) (_ow : Odd w) (_hc : 0 < c) (_oc : Odd c) (_hd : 0 < d)
      (_hp : ∀ p ∈ T, 1 < p ∧ 0 < g p)
      (_he : c*geom w (g w)*(∏ p ∈ T, geom p (g p)) =
        d*w^(2*g w)*(∏ p ∈ T, p^(2*g p))),
    w^(2*g w+1) ≤ c*w ∨ ∃ p ∈ T, p ≤ T.card*(d*(w-1)) := by
  intro geom w c d g T hw ow hc oc hd hp he
  have ne : c*w ≠ d*(w-1) := by
    have r := odd_ne (S:={w}) (d:=d) oc (by simp [ow]) (singleton_nonempty _)
    simpa using r
  have pre := pressures g (S:={w}) (R:=T) (by simp [hw]) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2) hc hd (by simpa [geom] using he)
  simp only [prod_singleton] at pre
  rcases lt_or_gt_of_ne ne with lt|gt
  · right
    obtain ⟨p,pm,_,pl⟩ := small_key (F:=id) (T:=T) lt
      (fun p h => Nat.lt_trans (by decide : 0 < 1) (hp p h).1) pre.1
    exact ⟨p,pm,pl.trans (Nat.div_le_self _ _)⟩
  · left
    have lt' := pre.2.1
    have hz : 0 < w^(2*g w+1) := pow_pos (by omega) _
    have be := Nat.mul_le_mul_right (w^(2*g w+1)) (Nat.succ_le_of_lt gt)
    nlinarith only [lt',be,congrArg (fun n => c*w*n) (Nat.sub_add_cancel hz)]

theorem growSide :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {a w m p E : ℕ} (_hw : 1 < w) (_ha : a ≤ w^m)
      (_h : p ≤ (w^m)^3) (_hp : 1 < p) {e : ℕ} (_he : e ≤ E+1),
    a * geom p e ≤ w^(m*(6*E+10)) ∧ a*p^(2*e) ≤ w^(m*(6*E+10)) := by
  intro geom a w m p E hw ha h hp e he
  have gl := geo_lt hp e
  have pl := Nat.pow_le_pow_left h (2*e+1)
  have le : w^m * ((w^m)^3)^(2*e+1) ≤ w^(m*(6*E+10)) := by
    rw [pow_mul, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (pow_pos (by omega) _) (by omega)
  exact ⟨(Nat.mul_le_mul ha (gl.le.trans pl)).trans le,
    (Nat.mul_le_mul ha ((Nat.pow_le_pow_right (by omega : 0 < p)
      (show 2*e ≤ 2*e+1 by omega)).trans pl)).trans le⟩

theorem ageBound :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {w E : ℕ} (g : ℕ → ℕ) (_hw : 1 < w) (_ow : Odd w)
      {c d m : ℕ} {T : Finset ℕ} (_hc : 0 < c) (_oc : Odd c) (_hd : 0 < d)
      (_hp : ∀ p ∈ T, 1 < p ∧ Odd p ∧ 0 < g p ∧ g p ≤ E+1)
      (_he : c*geom w (g w)*(∏ p ∈ T, geom p (g p)) =
        d*w^(2*g w)*(∏ p ∈ T, p^(2*g p)))
      (_hc' : c ≤ w^m) (_hd' : d ≤ w^m) (_hw' : w ≤ w^m) (_ht : T.card ≤ w^m),
    g w ≤ m*(6*E+10)^T.card := by
  intro geom w E g hw ow c d m T hc oc hd hp he hc' hd' hw' ht
  suffices ∀ n, T.card = n → g w ≤ m*(6*E+10)^n from this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing T c d m with
  | h n ih =>
    intro tn
    have wf : 0 < w := by omega
    rcases chooseSide hw ow hc oc hd (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) he with x|x
    · have le : w^(2*g w+1) ≤ w^(2*m) := by
        rw [two_mul m,pow_add w m m]
        exact x.trans (Nat.mul_le_mul hc' hw')
      have g1 : g w ≤ m := by
        by_contra! ht'
        exact ((Nat.pow_lt_pow_iff_right hw).mpr (by omega : 2*m < 2*g w+1)).not_ge le
      exact g1.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · obtain ⟨p,pm,pl⟩ := x
      have pp := hp p pm
      have p1 := pp.1
      have hi : p ≤ (w^m)^3 := by
        rw [show (3:ℕ) = 2+1 by rfl,pow_succ',pow_two]
        exact pl.trans (Nat.mul_le_mul ht (Nat.mul_le_mul hd' ((Nat.sub_le _ _).trans hw')))
      have cm := (growSide hw hc' hi pp.1 pp.2.2.2).1
      have dm := (growSide hw hd' hi pp.1 pp.2.2.2).2
      have eq : c * geom p (g p)*geom w (g w)*(∏ q ∈ T.erase p, geom q (g q)) =
          d * p^(2*g p)*w^(2*g w)*(∏ q ∈ T.erase p, q^(2*g q)) := by
        rw [← T.mul_prod_erase (fun q => geom q (g q)) pm,
          ← T.mul_prod_erase (fun q => q^(2*g q)) pm] at he
        linear_combination he
      have tt := card_erase_add_one pm
      have mm : w^m ≤ w^(m*(6*E+10)) :=
        Nat.pow_le_pow_right wf (Nat.le_mul_of_pos_right _ (by omega))
      have t := ih (T.erase p).card (by omega)
        (Nat.mul_pos hc (geo_pos p (g p))) (oc.mul (odd_block pp.2.1 (g p)))
        (Nat.mul_pos hd (pow_pos (by omega : 0 < p) _))
        (fun q h => hp q (mem_erase.mp h).2) eq cm dm (hw'.trans mm)
        ((card_le_card (erase_subset p T)).trans (ht.trans mm)) rfl
      rw [← tn,← tt,pow_succ',← mul_assoc]
      exact t

theorem startAge :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    ∀ {w b E : ℕ} (g : ℕ → ℕ) {Z : Finset ℕ} (_hw : w ∈ Z)
      (_hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
      (_he : b*(∏ p ∈ Z, geom p (g p)) = w*∏ p ∈ Z, p^(2*g p))
      (_hb : 0 < b) (_bl : b < w) (_bo : Odd b)
      (_eg : ∀ p ∈ Z.erase w, g p ≤ E+1),
    g w ≤ Z.card*(6*E+10)^(Z.erase w).card := by
  intro geom w b E g Z hw hp he hb bl bo eg
  have z := hp w hw
  have pw := z.1.one_lt
  have cc := card_erase_add_one hw
  have ww : w ≤ w^Z.card := by
    simpa only [pow_one] using (Nat.pow_le_pow_right z.1.pos (by omega : 1 ≤ Z.card))
  rw [← Z.mul_prod_erase (fun p => geom p (g p)) hw,
    ← Z.mul_prod_erase (fun p => p^(2*g p)) hw,← mul_assoc,← mul_assoc] at he
  exact ageBound g pw z.2.1 hb bo z.1.pos (fun p h =>
    let hh := hp p (mem_erase.mp h).2
    ⟨hh.1.one_lt,hh.2.1,hh.2.2,eg p h⟩)
    he (bl.le.trans ww) ww ww ((card_le_card (erase_subset w Z)).trans
      (Nat.le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left pw _))))

theorem outer :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    ∀ {Z : Finset ℕ} {w : ℕ} (g : ℕ → ℕ)
      (_hp : ∀ q ∈ Z, Nat.Prime q ∧ Odd q ∧ 0 < g q) (_h : indivisible w g Z),
    let E := ∑ q ∈ Z.erase w, (g q-1)
    g w ≤ Z.card*(6*E+10)^(Z.erase w).card := by
  intro geom parts indivisible Z w g hp h E
  obtain ⟨b,hb,bl,bo,he⟩ := coreEq hp h
  apply startAge g h.1 hp he hb bl bo
  intro p ph
  have hl : g p-1 ≤ E :=
    single_le_sum (f:=fun q => g q-1) (fun _ _ => Nat.zero_le _) ph
  omega

end Forced

theorem reduceExact {P R A B : ℕ} (hP : 0 < P) (hA : 0 < A)
    (cp : A.Coprime B) (he : B*P = A*R) :
    P / P.gcd R = A ∧ R / P.gcd R = B := by
  have hd : A ∣ P := cp.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right A R)
  obtain ⟨d,rfl⟩ := hd
  have dp : 0 < d := Nat.pos_of_mul_pos_left hP
  have hf : R = B*d := by
    apply Nat.mul_left_cancel hA
    rw [← he]
    ring
  rw [hf,Nat.gcd_mul_right,cp.gcd_eq_one,one_mul,Nat.mul_div_cancel _ dp,
    Nat.mul_div_cancel _ dp]
  exact ⟨rfl,rfl⟩

theorem rawHigher :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {g : ℕ → ℕ} {Z : Finset ℕ} (_hp : ∀ p ∈ Z, Nat.Prime p ∧ 0 < g p)
      (U : Finset ℕ) (_hu : U.Nonempty) (_s : U ⊆ Z),
    (rawPair g U).2 < (rawPair g U).1 := by
  intro geom rawPair g Z hp U hu s
  exact prod_lt_prod_of_nonempty (fun p h => pow_pos (hp p (s h)).1.pos _)
    (fun p h => geom_large (hp p (s h)).1.pos (hp p (s h)).2) hu

theorem numerator :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w b : ℕ} {Z : Finset ℕ} {g : ℕ → ℕ}
      (_pw : Nat.Prime w) (_hb : 0 < b) (_bl : b < w)
      (_he : b * (rawPair g Z).1 = w * (rawPair g Z).2),
    (rawPair g Z).1 / Nat.gcd (rawPair g Z).1 (rawPair g Z).2 = w := by
  intro geom rawPair w b Z g pw hb bl he
  exact (reduceExact (prod_pos (fun p _ => geo_pos p (g p))) pw.pos
    (pw.coprime_iff_not_dvd.mpr (fun h => bl.not_ge (Nat.le_of_dvd hb h))) he).1

theorem fromThree :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w b : ℕ} {Z : Finset ℕ} {g : ℕ → ℕ} (_avoid : H1)
      (_hw : 3 < w) (_hz : w ∈ Z) (_h3 : 3 ∈ Z)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b * (rawPair g Z).1 = w * (rawPair g Z).2)
      (_core : indivisible w g Z)
      (_bd : 2 ≤ (∑ p ∈ Z.erase w, (g p-1)) ∧
        Z.card ≤ 8+9*(∑ p ∈ Z.erase w, (g p-1))),
    False := by
  intro geom parts indivisible rawPair w b Z g avoid hw hz h3 hp hb bl he core bd
  let pending (z : ℕ × ℕ) := z.1.primeFactors \ z.2.primeFactors
  let visit (z : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
    if h : (pending z).Nonempty then
      let p := (pending z).min' h
      (z.1 * geom p e, z.2 * p^(2*e))
    else z
  have pp : ∀ p ∈ Z, Nat.Prime p ∧ 0 < g p := fun p h => ⟨(hp p h).1,(hp p h).2.2⟩
  obtain ⟨es,fe,po,ln,su⟩ := rooted pp core (rawHigher pp) {3}
    (singleton_subset_iff.mpr h3) (singleton_nonempty _)
  have ti : Z \ {3} = Z.erase 3 := by ext p; simp [and_comm]
  rw [ti] at ln su
  have a := avoid (g 3) (pp 3 h3).2 es po
  have init : rawPair g {3} = (geom 3 (g 3),3^(2*g 3)) := by simp [rawPair]
  change es.foldl visit (rawPair g {3}) = rawPair g Z at fe
  rw [init] at fe
  have ds : ((rawPair g Z).2).factorization w = 2*g w := by
    dsimp only [rawPair]
    rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (pp p h).1.ne_zero),
      sum_eq_single_of_mem w hz]
    · simp [Nat.factorization_pow,(pp w hz).1.factorization_self]
    · intro p h ne
      simp [Nat.factorization_pow,(pp p h).1.factorization,Ne.symm ne]
  have n : (rawPair g Z).1 / Nat.gcd (rawPair g Z).1 (rawPair g Z).2 = w :=
    numerator (pp w hz).1 hb bl he
  have dsup : (rawPair g Z).2.primeFactors = Z := productSupport pp
  have le := outer g hp core
  have sz := card_erase_add_one h3
  have cz := card_erase_add_one hz
  have cu : es.length + 1 = Z.card := by omega
  have gu : (g 3-1)+(es.map (fun e => e-1)).sum = (g w-1)+∑ p ∈ Z.erase w, (g p-1) := by
    rw [su,Z.add_sum_erase (fun p => g p-1) h3,Z.add_sum_erase (fun p => g p-1) hz]
  have eu : (g 3-1)+(es.map (fun e => e-1)).sum-(g w-1) = ∑ p ∈ Z.erase w, (g p-1) := by omega
  have wu : es.length = (Z.erase w).card := by omega
  change (let z := es.foldl visit (geom 3 (g 3),3^(2*g 3))
          let r := z.1 / Nat.gcd z.1 z.2
          let d := z.2.factorization r / 2
          let E := (g 3-1) + (es.map (fun e => e-1)).sum - (d-1)
          z.2.primeFactors.card = es.length+1 → 3 < r → 2 ≤ E →
            es.length+1 ≤ 8+9*E → d ≤ (es.length+1)*(6*E+10)^es.length →
            r ∉ z.2.primeFactors) at a
  dsimp only at a
  rw [fe,dsup,n,ds,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    eu,cu,wu] at a
  exact a rfl hw bd.1 bd.2 le hz

theorem heavyPart :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w : ℕ} {Z : Finset ℕ} {g : ℕ → ℕ} (_n3 : 3 ∉ Z)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p) (_core : indivisible w g Z)
      (_bd : 2 ≤ ∑ p ∈ Z.erase w, (g p-1))
      (_cl : ∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z),
    let H := Z.filter (fun p => 2 ≤ g p)
    let T := Z \ H
    H.Nonempty ∧ (∀ p ∈ H, Nat.Prime p ∧ 3 < p ∧ 2 ≤ g p) ∧
    (∀ p ∈ T, g p = 1) ∧
    (∀ r ∈ T, 5 ≤ r ∧ r%3=2 ∧ (r^2+r+1).primeFactors ⊆ H) ∧
    (rawPair g H).1.primeFactors \ H = T := by
  intro geom parts indivisible rawPair w Z g n3 hp core bd cl
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  intro H T
  have hs : H ⊆ Z := filter_subset _ _
  have ts : T ⊆ Z := sdiff_subset
  have pp : ∀ p ∈ Z, Nat.Prime p ∧ 0 < g p := fun p h => ⟨(hp p h).1,(hp p h).2.2⟩
  have lo (p) (m : p ∈ Z) : 5 ≤ p := by
    obtain ⟨pr,⟨i,e⟩,_⟩ := hp p m
    have := pr.two_le
    have ne : p ≠ 3 := by rintro rfl; exact n3 m
    omega
  have one (p) (m : p ∈ T) : g p = 1 := by
    have := (hp p (ts m)).2.2
    have n : ¬ 2 ≤ g p := fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨ts m,h⟩)
    omega
  have ex : H.Nonempty := by
    by_contra h
    have z : (∑ p ∈ Z.erase w, (g p-1)) = 0 := by
      apply sum_eq_zero
      intro p m
      have mt : p ∈ T := mem_sdiff.mpr ⟨(mem_erase.mp m).2,fun t => h ⟨p,t⟩⟩
      rw [one p mt,tsub_self]
    omega
  have res (p) (m : p ∈ T) : p%3=2 := by
    have pr := (hp p (ts m)).1
    have l := lo p (ts m)
    have h0 : p%3 ≠ 0 := by
      intro h
      have := pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have h1 : p%3 ≠ 1 := fun h => n3 (cl p (ts m) 3 Nat.prime_three
      (by rw [one p m,simpGeom];exact divThreeGeom h))
    omega
  have target (p) (m : p ∈ T) (t) (pr : Nat.Prime t) (dv : t ∣ geom p (g p)) : t ∈ H := by
    have tZ := cl p (ts m) t pr dv
    by_contra nh
    have r := res t (mem_sdiff.mpr ⟨tZ,nh⟩)
    rw [one p m,simpGeom] at dv
    have c := congruence3 pr dv
    omega
  refine ⟨ex,fun p m => ⟨(pp p (hs m)).1,by have := lo p (hs m);omega,(mem_filter.mp m).2⟩,
    one,?_,?_⟩
  · intro r m
    refine ⟨lo r (ts m),res r m,?_⟩
    intro p h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact target r m p pr (by rw [one r m,simpGeom]; exact d)
  ext r
  have pos : 0 < (rawPair g H).1 := prod_pos (fun p _ => geo_pos p (g p))
  constructor
  · intro mr
    obtain ⟨m,n⟩ := mem_sdiff.mp mr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp m
    obtain ⟨p,i,dp⟩ := (pr.prime.dvd_finsetProd_iff (fun p => geom p (g p))).mp d
    exact mem_sdiff.mpr ⟨cl p (hs i) r pr dp,n⟩
  · intro m
    obtain ⟨rz,rn⟩ := mem_sdiff.mp m
    have sub : H ⊆ Z.erase r := fun p h =>
      mem_erase.mpr ⟨by rintro rfl;exact rn h,hs h⟩
    have nt := ex.mono sub
    have lt : (Z.erase r).card < Z.card := by have := card_erase_add_one rz;omega
    have us := erase_subset r Z
    obtain ⟨⟨p,i⟩,su⟩ := mustGrow pp core nt us lt (rawHigher pp _ nt us)
    have eq : p = r := by
      obtain ⟨a,b⟩ := mem_sdiff.mp (su i)
      by_contra n
      exact b (mem_erase.mpr ⟨n,a⟩)
    subst p
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp i).1
    obtain ⟨q,t,dq⟩ := (pr.prime.dvd_finsetProd_iff (fun q => geom q (g q))).mp d
    have u : q ∈ H := by
      by_contra n
      exact rn (target q (mem_sdiff.mpr ⟨us t,n⟩) r pr dq)
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,
      dq.trans (dvd_prod_of_mem (fun q => geom q (g q)) u),pos.ne'⟩,rn⟩

theorem entryBound :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w : ℕ} {g : ℕ → ℕ} {Z : Finset ℕ}
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ 0 < g p) (_c : indivisible w g Z),
    (rawPair g Z).1 ≤ w^(∏ p ∈ Z, (2*g p+2)) := by
  intro geom parts indivisible rawPair w g Z hp c
  have a := capProduct hp c (rawHigher hp) {w} (singleton_subset_iff.mpr c.1)
    (singleton_nonempty _)
  have one : (rawPair g {w}).1 = geom w (g w) := by simp [rawPair]
  have er : Z \ {w} = Z.erase w := by ext p; simp [and_comm]
  rw [one,er] at a
  rw [← Z.mul_prod_erase (fun p => 2*g p+2) c.1,pow_mul]
  exact a.trans (Nat.pow_le_pow_left ((geo_lt (hp _ c.1).1.one_lt _).le.trans
    (Nat.pow_le_pow_right (hp _ c.1).1.pos (by omega))) _)

theorem fromHeavy :
    let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
    let indivisible (w : ℕ) (g : ℕ → ℕ) (Z : Finset ℕ) : Prop :=
      w ∈ Z ∧ (parts w g Z).1 ∣ (parts w g Z).2 ∧
        ∀ U, U ⊆ Z → w ∈ U → (parts w g U).1 ∣ (parts w g U).2 → Z.card ≤ U.card
    let rawPair (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
      (∏ p ∈ U, geom p (g p), ∏ p ∈ U, p^(2*g p))
    ∀ {w b : ℕ} {Z : Finset ℕ} {g : ℕ → ℕ} (_avoid : H2)
      (_hw : 3 < w) (_hz : w ∈ Z) (_n3 : 3 ∉ Z)
      (_hp : ∀ p ∈ Z, Nat.Prime p ∧ Odd p ∧ 0 < g p)
      (_hb : 0 < b) (_bl : b < w)
      (_he : b * (rawPair g Z).1 = w * (rawPair g Z).2)
      (_core : indivisible w g Z)
      (_bd : 2 ≤ (∑ p ∈ Z.erase w, (g p-1)) ∧
        Z.card ≤ 8+9*(∑ p ∈ Z.erase w, (g p-1)))
      (_cl : ∀ p ∈ Z, ∀ t : ℕ, t.Prime → t ∣ geom p (g p) → t ∈ Z)
      (_num : w^2 ≤ (2*Z.card+1)^(∏ p ∈ Z.erase w, 2*g p)),
    False := by
  intro geom parts indivisible rawPair w b Z g avoid hw hz n3 hp hb bl he core bd cl num
  have simpGeom (x : ℕ) : geom x 1 = x^2+x+1 := simpGeom x
  let H := Z.filter (fun p => 2 ≤ g p)
  let T := Z \ H
  let f := fun p => if p ∈ H then g p else 1
  have hs : H ⊆ Z := filter_subset _ _
  have union : H ∪ T = Z := union_sdiff_of_subset hs
  obtain ⟨_,hh,one,allT,eq⟩ := heavyPart n3 hp core bd.1 cl
  have two : 2 ≤ H.card := by
    by_contra! low
    have unique := card_le_one.mp (show H.card ≤ 1 by omega)
    have some : ∃ q ∈ Z.erase w, 2 ≤ g q := by
      by_contra! thin
      have zero : (∑ q ∈ Z.erase w, (g q-1)) = 0 :=
        sum_eq_zero (fun q m => Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (thin q m)))
      have := bd.1
      omega
    obtain ⟨q,m,high⟩ := some
    obtain ⟨ne,qz⟩ := mem_erase.mp m
    have qh : q ∈ H := mem_filter.mpr ⟨qz,high⟩
    have thin (p) (pz : p ∈ Z) (n : p ≠ q) : p ∈ T :=
      mem_sdiff.mpr ⟨pz,fun ph => n (unique p ph q qh)⟩
    have red : w%3 ≠ 1 := by
      have := (allT w (thin w hz ne.symm)).2.1
      omega
    obtain ⟨cap,_,simple⟩ := supportInfo g hz hp he
    have small := cap 3 hw.ne
    rw [if_neg n3] at small
    exact n3 (outsideClass g hw hz qz ne hp hb bl he
      (fun p m _ n => one p (thin p m n)) high red simple
      (small.trans (Nat.zero_le _))).1
  have a := avoid H two g hh
  have t : (rawPair g H).1.primeFactors \ H = T := eq
  have a' := a (t.symm ▸ allT)
  have fe (p) (m : p ∈ Z) : f p = g p := by
    unfold f
    split
    · rfl
    · exact (one p (mem_sdiff.mpr ⟨m,by assumption⟩)).symm
  have den : (∏ p ∈ Z, p^(2*f p)) = (rawPair g Z).2 :=
    prod_congr rfl (fun p m => by rw [fe p m])
  have ng : (rawPair g H).1 * (∏ r ∈ T, (r^2+r+1)) = (rawPair g Z).1 := by
    have g1 : (∏ r ∈ T, (r^2+r+1)) = ∏ r ∈ T, geom r (g r) :=
      prod_congr rfl (fun p m => by rw [one p m,simpGeom])
    rw [g1,mul_comm]
    exact prod_sdiff hs
  have pow : (∏ p ∈ Z.erase w, 2*f p) = ∏ p ∈ Z.erase w, 2*g p :=
    prod_congr rfl (fun p m => by rw [fe p (mem_erase.mp m).2])
  have jp : (∏ p ∈ Z, (2*f p+2)) = ∏ p ∈ Z, (2*g p+2) :=
    prod_congr rfl (fun p m => by rw [fe p m])
  have sum : (∑ p ∈ Z.erase w, (f p-1)) = ∑ p ∈ Z.erase w, (g p-1) :=
    sum_congr rfl (fun p m => by rw [fe p (mem_erase.mp m).2])
  have nw := numerator (hp w hz).1 hb bl he
  let P := fun Y : Finset ℕ =>
    let U := H ∪ Y
    let L := ∏ p ∈ U, p^(2*f p)
    let N := (rawPair g H).1 * ∏ r ∈ Y, (r^2+r+1)
    let r := N / Nat.gcd N L
    let E := ∑ p ∈ U.erase r, (f p-1)
    let k := U.card
    let B := ∏ p ∈ U.erase r, 2*f p
    let J := ∏ p ∈ U, (2*f p+2)
    3 < r → 2 ≤ E → k ≤ 8+9*E → f r ≤ k*(6*E+10)^(k-1) →
      r^2 ≤ (2*k+1)^B → N ≤ r^J → r ∉ U
  change P ((rawPair g H).1.primeFactors \ H) at a'
  rw [t] at a'
  dsimp only [P] at a'
  rw [union,ng,den,nw,sum,fe w hz,pow,jp,← card_erase_of_mem hz] at a'
  exact a' hw bd.1 bd.2 (outer g hp core) num
    (entryBound (fun p m => ⟨(hp p m).1,(hp p m).2.2⟩) core) hz

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro first second
  let geom (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
  let parts (w : ℕ) (g : ℕ → ℕ) (U : Finset ℕ) : ℕ × ℕ :=
    (∏ p ∈ U, geom p (g p), w * ∏ p ∈ U, p^(2*g p))
  apply of_no_balance
  intro w b k _ hw _ _ _ _ hyp
  obtain ⟨Z,g,_,hwz,hp,he⟩ := hyp
  have divides : (parts w g Z).1 ∣ (parts w g Z).2 :=
    ⟨b,he.symm.trans (mul_comm _ _)⟩
  obtain ⟨Y,sub,core⟩ := chooseCore hwz divides
  have py : ∀ p ∈ Y, Nat.Prime p ∧ Odd p ∧ 0 < g p := fun p h => hp p (sub h)
  obtain ⟨c,hc,cl,co,eq⟩ := coreEq py core
  have bounds := degreeTwo g hw core.1 py hc cl co eq
  by_cases h3 : 3 ∈ Y
  · exact fromThree first hw core.1 h3 py hc cl eq core bounds
  · exact fromHeavy second hw core.1 h3 py hc cl eq core bounds
      (supportInfo g core.1 py eq).2.1 (uniform g core.1 py hc eq)

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1
