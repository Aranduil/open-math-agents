import OMAReductions.R_oeis_a269361_R1_H1_R2_H2_R1

-- Reduction oeis-a269361.R1.H1.R2.H2.R1.H2.R2 of step oeis-a269361.R1.H1.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
## Reducing the common multiplier problem to carry paths

Fix a permitted y. Reading bits from the bottom, we construct two fibbinary
strings z and t with y*z = 2^(k+1)*c + t. At every step the remaining carry c
is less than y. A repeated carry supplies a block b on the input and d on
the output. Inserting this block j times preserves the carry for every j.

At the top, we can choose an arbitrarily long head a with y*a+c fibbinary
and 4/5 < a / 2^r < 6/5. The middle range of y uses alternating leading bits.
The low block of this top construction corrects the residue modulo y.
The resulting integer n has head a, j copies of b, then z, with a separating
zero at each join. We have already secured the fibbinary product y*n.

The two remaining hypotheses concern heads below and above a power of two.
For each fixed pair of blocks, only sufficiently long heads matter. The
threshold may depend on both blocks. A fibbinary head works immediately.

For a choice of j, the graph reads a multiplier s and the output n*s+a from
low to high. Its state stores the carry and two previous bits. All reachable
carries are less than n, since c < n and i ≤ 1 give (c+n*i)/2 < n. Thus
there are at most 4*n states to examine for this j. Only one j needs to work.
A path to zero gives the final multiplier u = 2^(k+(p+1)*j+1)*s+1.

For background on ratio automata see J. V. F. Meleshko, Automata and
Ratio Sets (2022), section 2.3. The carry approach was also motivated by
the argument of @IvanTrendafilov and @drdedge in oeis-a269363.R2.H1.
-/

namespace OMA.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R2
open OMA.S_oeis_a269361

-- Separated copies adapted from FibbinaryScale by @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/proofs/oeis-a269363.R2.H1.lean#L214-L279 (via LTS Wiki)

private lemma separate {b x k : ℕ} (hb : IsFibbinary b) (hx : IsFibbinary x)
    (h : b < 2^k) : IsFibbinary (2^(k+1)*x+b) := by
  have h' : b < 2^(k+1) := by rw [pow_succ]; omega
  intro j hbad
  simp only [Nat.testBit_two_pow_mul_add x h'] at hbad
  by_cases hj : j < k
  · rw [if_pos (show j < k+1 by omega),if_pos (show j+1 < k+1 by omega)] at hbad
    exact hb j hbad
  by_cases he : j = k
  · subst j
    rw [if_pos (show k < k+1 by omega),Nat.testBit_lt_two_pow h] at hbad
    exact Bool.false_ne_true hbad.1
  rw [if_neg (show ¬j < k+1 by omega),if_neg (show ¬j+1 < k+1 by omega),
    show j+1-(k+1)=j-(k+1)+1 by omega] at hbad
  exact hx _ hbad

private lemma fibone : IsFibbinary 1 := fun i => by cases i <;> simp [Nat.testBit_succ]
private lemma fibzero : IsFibbinary 0 := fun i => by simp

-- A transitive finite relation with an outgoing edge everywhere has a reachable loop.
private lemma cycle {α : Type} [Finite α] (P : α → Prop) (T : α → α → Prop)
    (trans : ∀ {u v w}, T u v → T v w → T u w)
    (extend : ∀ {u v}, P u → T u v → P v) (start : ∃ c, P c)
    (step : ∀ c, ∃ d, T c d) : ∃ c, P c ∧ T c c := by
  classical
  obtain ⟨c,hc⟩ := start
  choose f hf using step
  let w : ℕ → α := fun i => f^[i] c
  have hw (i : ℕ) : T (w i) (w (i+1)) := by
    unfold w
    rw [Function.iterate_succ_apply']
    exact hf _
  have hp (i : ℕ) : P (w i) := by
    induction i with
    | zero => exact hc
    | succ i ih => exact extend ih (hw i)
  have path (i j : ℕ) (lt : i < j) : T (w i) (w j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : i = j
      · subst j; exact hw i
      exact trans (ih (by omega)) (hw j)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite w
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨w i,hp i,eq.symm ▸ path i j h⟩
  · exact ⟨w j,hp j,eq ▸ path j i h⟩

private lemma bound_block {k p z b : ℕ} (hz : z < 2^k) (hb : b < 2^p) :
    2^(k+1)*b+z < 2^(k+1+p) := by
  rw [pow_add _ (k+1) p]
  have t := Nat.mul_le_mul_left (2^(k+1)) hb
  rw [Nat.mul_succ] at t
  have h : z < 2^(k+1) := by rw [pow_succ]; omega
  omega

-- An even carry consumes one zero. The two odd residues use the bit pairs 01 and 00
-- on opposite sides, leaving a zero before the next block.
private lemma find_cycle (y : ℕ) (hy : y%4=1) :
    ∃ c k z t p b d : ℕ, c < y ∧ 0 < k ∧ z%4=1 ∧
      z < 2^k ∧ t < 2^k ∧ IsFibbinary z ∧ IsFibbinary t ∧ y*z=2^(k+1)*c+t ∧
      b < 2^p ∧ d < 2^p ∧ IsFibbinary b ∧ IsFibbinary d ∧ y*b+c=2^(p+1)*c+d := by
  let T := fun u v : Fin y => ∃ k z t : ℕ, z < 2^k ∧ t < 2^k ∧
      IsFibbinary z ∧ IsFibbinary t ∧ y*z+u.val=2^(k+1)*v.val+t
  let P := fun v : Fin y => ∃ k z t : ℕ, 0 < k ∧ z%4=1 ∧ z < 2^k ∧ t < 2^k ∧
      IsFibbinary z ∧ IsFibbinary t ∧ y*z=2^(k+1)*v.val+t
  have trans : ∀ {u v w}, T u v → T v w → T u w := by
    rintro u v w ⟨k,z,t,hz,ht,fz,ft,e⟩ ⟨p,b,d,hb,hd,fb,fd,g⟩
    refine ⟨k+1+p,_,_,bound_block hz hb,bound_block ht hd,separate fz fb hz,
      separate ft fd ht,?_⟩
    rw [mul_add,add_assoc,e,mul_left_comm,← add_assoc,← mul_add,g,
      show k+1+p+1=k+1+(p+1) by omega,pow_add _ (k+1)]
    ring
  have extend : ∀ {u v}, P u → T u v → P v := by
    rintro u v ⟨k,z,t,pk,rz,hz,ht,fz,ft,e⟩ ⟨p,b,d,hb,hd,fb,fd,g⟩
    refine ⟨k+1+p,_,_,by omega,?_,bound_block hz hb,bound_block ht hd,
      separate fz fb hz,separate ft fd ht,?_⟩
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pk.ne'
      rw [show (2:ℕ)^(l.succ+1)*b = 4*(2^l*b) by rw [pow_succ,pow_succ]; ring]
      omega
    · rw [mul_add,e,mul_left_comm,← add_assoc,← mul_add,g,
        show k+1+p+1=k+1+(p+1) by omega,pow_add _ (k+1)]
      ring
  have start : ∃ c, P c := by
    refine ⟨⟨y/4,by omega⟩,1,1,1,by decide,rfl,by decide,by decide,fibone,fibone,?_⟩
    norm_num; omega
  have step : ∀ u, ∃ v, T u v := by
    intro u
    have hu := u.isLt
    by_cases e : u.val%2=0
    · refine ⟨⟨u.val/2,by omega⟩,0,0,0,by decide,by decide,fibzero,fibzero,?_⟩
      norm_num; omega
    by_cases f : u.val%4=1
    · refine ⟨⟨u.val/4,by omega⟩,1,0,1,by decide,by decide,fibzero,fibone,?_⟩
      norm_num; omega
    · refine ⟨⟨(u.val+y)/4,by omega⟩,1,1,0,by decide,by decide,fibone,fibzero,?_⟩
      norm_num; omega
  obtain ⟨c,⟨k,z,t,hk,rz,hz,ht,fz,ft,e⟩,q⟩ := cycle P T trans extend start step
  obtain ⟨p,b,d,hb,hd,fb,fd,g⟩ := q
  exact ⟨c.val,k,z,t,p,b,d,c.isLt,hk,rz,hz,ht,fz,ft,e,hb,hd,fb,fd,g⟩

private lemma geom_succ (k i : ℕ) :
    (∑ j ∈ Finset.range (i+1), ((2:ℕ)^(k+1))^j) =
      2^(k+1)*(∑ j ∈ Finset.range i, ((2:ℕ)^(k+1))^j)+1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ',pow_zero]

private lemma rep_fib {k b : ℕ} (fb : IsFibbinary b) (hb : b < 2^k) (i : ℕ) :
    IsFibbinary (b*(∑ j ∈ Finset.range i, ((2:ℕ)^(k+1))^j)) := by
  induction i with
  | zero => simpa using fibzero
  | succ i ih =>
    rw [geom_succ, mul_add, mul_one, mul_left_comm]
    exact separate fb ih hb

-- Repeat the loop exactly j times, keeping the two output strings separated.
private lemma pump {y c k z t p b d : ℕ} (hz : z < 2^k) (ht : t < 2^k)
    (fz : IsFibbinary z) (ft : IsFibbinary t) (e : y*z=2^(k+1)*c+t)
    (hb : b < 2^p) (hd : d < 2^p) (fb : IsFibbinary b) (fd : IsFibbinary d)
    (g : y*b+c=2^(p+1)*c+d) (j : ℕ) :
    let L := k+(p+1)*j
    let x := 2^(k+1)*(b*(∑ i ∈ Finset.range j, ((2:ℕ)^(p+1))^i))+z
    ∃ t' : ℕ, x < 2^L ∧ t' < 2^L ∧ IsFibbinary x ∧ IsFibbinary t' ∧
      y*x=2^(L+1)*c+t' := by
  induction j with
  | zero => simpa using (show ∃ u : ℕ, z < 2^k ∧ u < 2^k ∧ IsFibbinary z ∧
      IsFibbinary u ∧ y*z=2^(k+1)*c+u from ⟨t,hz,ht,fz,ft,e⟩)
  | succ j ih =>
    dsimp only at ih ⊢
    obtain ⟨u,hx,hu,fx,fu,eq⟩ := ih
    rw [Finset.sum_range_succ,mul_add b,mul_add (2^(k+1)),
        add_right_comm,add_comm _ (2^(k+1)*(b*(2^(p+1))^j)),
        show (2:ℕ)^(k+1)*(b*(2^(p+1))^j) = 2^(k+(p+1)*j+1)*b by
          rw [← pow_mul,show k+(p+1)*j+1=k+1+(p+1)*j by omega, pow_add _ (k+1)]; ring,
        Nat.mul_succ,show k+((p+1)*j+(p+1))=k+(p+1)*j+1+p by omega]
    refine ⟨_,bound_block hx hb,bound_block hu hd,separate fx fb hx,separate fu fd hu,?_⟩
    rw [mul_add,eq,mul_left_comm,← add_assoc,← mul_add,g,
      show k+(p+1)*j+1+p+1=k+(p+1)*j+1+(p+1) by omega, pow_add _ (k+(p+1)*j+1)]
    ring

-- Put a prescribed leading pattern above a residue correction made of separated ones.
-- The strict margins allow the contribution of the low digits to be arbitrarily small.
private lemma make_top {y c x d : ℕ} (R : ℕ) (hy : y%4=1) (py : 1 < y) (hc : c < y)
    (fx : IsFibbinary x) (lo : 4*y*2^d < 5*x) (hi : 5*x < 6*y*2^d) :
    ∃ a r : ℕ, R ≤ r ∧ 4*2^r < 5*a ∧ 5*a < 6*2^r ∧ IsFibbinary (y*a+c) := by
  let k := y.totient - 1
  have hφ := Nat.totient_pos.mpr (show 0 < y by omega)
  have co : Nat.Coprime 2 y := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hm : 2^(k+1) ≡ 1 [MOD y] := by
    rw [show k+1=y.totient by unfold k; omega]
    exact Nat.ModEq.pow_totient co
  have key (n : ℕ) : (∑ i ∈ Finset.range n, ((2:ℕ)^(k+1))^i) ≡ n [MOD y] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [geom_succ]
      simpa only [one_mul] using (hm.mul ih).add (Nat.ModEq.refl 1)
  let L := c+y-x%y
  let b := ∑ i ∈ Finset.range L, ((2:ℕ)^(k+1))^i
  have fb : IsFibbinary b := by
    have hk : 0 < k := by
      by_contra! hz
      have hzero : k+1=1 := by omega
      rw [hzero,pow_one] at hm
      have he := Nat.modEq_iff_dvd' (show 1 ≤ 2 by omega) |>.mp hm.symm
      norm_num at he
      omega
    simpa [b] using rep_fib fibone (one_lt_pow₀ (by decide) hk.ne') L
  let B := 5*b+5*y+R+2
  let e := y.totient*B
  have big : B ≤ e := Nat.le_mul_of_pos_left B hφ
  have pow : B < 2^e := big.trans_lt Nat.lt_two_pow_self
  have em : 2^e ≡ 1 [MOD y] := by
    unfold e
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient co).pow B
  have cong : 2^e*x+b ≡ c [MOD y] := by
    have rem : x ≡ x%y [MOD y] := (Nat.mod_mod x y).symm
    have hL : x%y+L=c+y := by unfold L; have := Nat.mod_lt x (show 0 < y by omega); omega
    have h := (em.mul rem).add (key L)
    rw [one_mul,hL] at h
    exact h.trans (by simp [Nat.ModEq])
  have le : c ≤ 2^e*x+b := by
    have px : 0 < x := by omega
    have := Nat.le_mul_of_pos_right (2^e) px
    unfold B at pow
    omega
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' le).mp cong.symm
  have eq : y*a+c=2^e*x+b := by omega
  refine ⟨a,d+e,by unfold B at big; omega,?_,?_,?_⟩
  · refine Nat.lt_of_mul_lt_mul_left (a := y) ?_
    rw [pow_add]
    have t := Nat.mul_le_mul_left (2^e) (show 4*y*2^d+1 ≤ 5*x by omega)
    unfold B at pow
    nlinarith only [t,eq,pow,hc,Nat.zero_le b]
  · refine Nat.lt_of_mul_lt_mul_left (a := y) ?_
    rw [pow_add]
    have t := Nat.mul_le_mul_left (2^e) (show 5*x+1 ≤ 6*y*2^d by omega)
    unfold B at pow
    nlinarith only [t,eq,pow,Nat.zero_le y,Nat.zero_le c]
  · rw [eq]
    obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by unfold B at big; omega)
    rw [he]
    apply separate fb fx
    rw [he,pow_succ] at pow
    unfold B at pow
    omega

private lemma alternating (j : ℕ) :
    ∃ x : ℕ, IsFibbinary x ∧ 3*x+1 = 4*2^j*2^j := by
  induction j with
  | zero => exact ⟨1,fibone,rfl⟩
  | succ j ih =>
    obtain ⟨x,hx,e⟩ := ih
    refine ⟨2^(1+1)*x+1,separate fibone hx (by decide : 1 < 2^1),?_⟩
    rw [pow_succ _ j,show (2:ℕ)^(1+1)=4 by decide]
    nlinarith only [e]

-- The leading patterns are one, an alternating word, and one at the next scale.
private lemma choose_top (y c R : ℕ) (hy : y%4=1) (py : 1 < y) (hc : c < y) :
    ∃ a r : ℕ, R ≤ r ∧ 4*2^r < 5*a ∧ 5*a < 6*2^r ∧ IsFibbinary (y*a+c) := by
  have h := Nat.log2_self_le (show y≠0 by omega)
  have h' := Nat.lt_log2_self (n:=y)
  rw [pow_succ] at h'
  by_cases lo : 4*y < 5*2^y.log2
  · refine make_top (x:=2^y.log2*1) (d:=0) R hy py hc ((FibGraph.fibShift _ _).mpr fibone) ?_ ?_ <;>
      norm_num <;> omega
  by_cases hi : 3*y < 5*2^y.log2
  · obtain ⟨x,fx,ex⟩ := alternating y.log2
    refine make_top (x:=x) (d:=y.log2) R hy py hc fx ?_ ?_
    · have t := Nat.mul_le_mul_right (2^y.log2) (show 3*y+1 ≤ 5*2^y.log2 by omega)
      have hp : 2 ≤ 2^y.log2 := by omega
      nlinarith only [ex,t,hp]
    · have t := Nat.mul_le_mul_right (2^y.log2) (le_of_not_gt lo)
      nlinarith only [ex,t,Nat.zero_le (2^y.log2 * 2^y.log2)]
  · have strict : 5*2^y.log2 < 3*y := by
      have hn : y.log2 ≠ 0 := by intro e; rw [e] at h'; norm_num at h'; omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hj,pow_succ] at hi ⊢
      omega
    refine make_top (x:=2^(y.log2+1)*1) (d:=0) R hy py hc ((FibGraph.fibShift _ _).mpr fibone) ?_ ?_ <;>
      rw [pow_succ _ y.log2] <;> norm_num <;> omega

private lemma join_bit (x e : ℕ) (h : IsFibbinary x) (he : e ≤ 1)
    (hg : x%2 + e ≤ 1) : IsFibbinary (2*x+e) := by
  have hd : (2*x+e)/2=x := by omega
  intro i hbad
  cases i with
  | zero =>
    rw [Nat.testBit_zero,Nat.testBit_succ,hd,Nat.testBit_zero] at hbad
    simp at hbad
    omega
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ (2*x+e),hd] at hbad
    exact h i hbad

-- Read the path backwards to certify the two fibbinary integers.
private lemma read_path {n a : ℕ} (h : Relation.ReflTransGen
          (fun v w : ℕ × ℕ × ℕ => ∃ i : ℕ, v.2.1+i ≤ 1 ∧ v.2.2+(v.1+n*i)%2 ≤ 1 ∧
            w = ((v.1+n*i)/2,i,(v.1+n*i)%2))
          (a,0,0) (0,0,0)) :
    ∃ s : ℕ, IsFibbinary s ∧ IsFibbinary (n*s+a) := by
  let accept (v : ℕ × ℕ × ℕ) : Prop := ∃ s : ℕ, IsFibbinary s ∧ IsFibbinary (n*s+v.1) ∧
      s%2+v.2.1 ≤ 1 ∧ (n*s+v.1)%2+v.2.2 ≤ 1
  have back {c p q i : ℕ} (hp : p+i ≤ 1) (hq : q+(c+n*i)%2 ≤ 1)
      (hv : accept ((c+n*i)/2,i,(c+n*i)%2)) : accept (c,p,q) := by
    obtain ⟨s,fs,ft,es,et⟩ := hv
    dsimp at es et ft
    have e : n*(2*s+i)+c = 2*(n*s+(c+n*i)/2)+(c+n*i)%2 := by
      rw [mul_add n,mul_left_comm n]
      omega
    refine ⟨2*s+i,join_bit _ _ fs (by omega) es,?_,?_,?_⟩
    · dsimp
      rw [e]
      exact join_bit _ _ ft (by omega) et
    · dsimp; omega
    · dsimp; rw [e]; omega
  have h0 : accept (0,0,0) := ⟨0,fibzero,by simpa using fibzero,by simp,by simp⟩
  suffices accept (a,0,0) by
    obtain ⟨s,fs,ft,-⟩ := this
    exact ⟨s,fs,ft⟩
  generalize hx : ((0,0,0) : ℕ × ℕ × ℕ) = x at h h0
  clear hx
  induction h with
  | refl => exact h0
  | tail _ e ih =>
    obtain ⟨i,hi,he,rfl⟩ := e
    exact ih (back hi he h0)

-- Add a low one to the shifted multiplier. The two top products meet the low blocks.
private lemma finish_tail {y a z t c k s : ℕ} (hk : 0 < k) (hz : z < 2^k) (ht : t < 2^k)
    (fz : IsFibbinary z) (ft : IsFibbinary t) (pz : 0 < z)
    (eq : y*z = 2^(k+1)*c+t) (fa : IsFibbinary (y*a+c))
    (fs : IsFibbinary s) (fr : IsFibbinary ((2^(k+1)*a+z)*s+a)) :
    ∃ u w : ℕ, 0 < u ∧ IsFibbinary u ∧ 0 < w ∧ IsFibbinary (u*w) ∧ IsFibbinary (y*w) := by
  have b : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  refine ⟨2^(k+1)*s+1,2^(k+1)*a+z,by omega,separate fibone fs b,by omega,?_,?_⟩
  · convert separate fz fr hz using 1
    ring
  · rw [mul_add,eq,mul_left_comm,← add_assoc,← mul_add]
    exact separate ft fa ht

/-- Heads strictly between four fifths of a power of two and the power itself. -/
def H1 : Prop :=
  ∀ k p z b : ℕ, 0 < k → z%4=1 → z < 2^k → IsFibbinary z →
    0 < b → b < 2^p → IsFibbinary b →
    ∃ R : ℕ, ∀ a r : ℕ, R ≤ r → 4*2^r < 5*a → a < 2^r → ¬ IsFibbinary a →
      ∃ j : ℕ, let n := 2^(k+(p+1)*j+1)*a +
          (2^(k+1)*(b*(∑ i ∈ Finset.range j, ((2:ℕ)^(p+1))^i))+z)
        Relation.ReflTransGen
          (fun v w : ℕ × ℕ × ℕ => ∃ i : ℕ, v.2.1+i ≤ 1 ∧ v.2.2+(v.1+n*i)%2 ≤ 1 ∧
            w = ((v.1+n*i)/2,i,(v.1+n*i)%2))
          (a,0,0) (0,0,0)

/-- Heads strictly between a power of two and six fifths of that power. -/
def H2 : Prop :=
  ∀ k p z b : ℕ, 0 < k → z%4=1 → z < 2^k → IsFibbinary z →
    0 < b → b < 2^p → IsFibbinary b →
    ∃ R : ℕ, ∀ a r : ℕ, R ≤ r → 2^r < a → 5*a < 6*2^r → ¬ IsFibbinary a →
      ∃ j : ℕ, let n := 2^(k+(p+1)*j+1)*a +
          (2^(k+1)*(b*(∑ i ∈ Finset.range j, ((2:ℕ)^(p+1))^i))+z)
        Relation.ReflTransGen
          (fun v w : ℕ × ℕ × ℕ => ∃ i : ℕ, v.2.1+i ≤ 1 ∧ v.2.2+(v.1+n*i)%2 ≤ 1 ∧
            w = ((v.1+n*i)/2,i,(v.1+n*i)%2))
          (a,0,0) (0,0,0)

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 y py hy
  obtain ⟨c,k,z,t,p,b,d,hc,hk,rz,hz,ht,fz,ft,e,hb,hd,fb,fd,g⟩ := find_cycle y hy
  by_cases bz : b = 0
  · have le : 2 ≤ (2:ℕ)^(p+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^p := by positivity
      omega
    have h := Nat.mul_le_mul_right c le
    rw [bz,mul_zero] at g
    have eq : c=0 := by omega
    refine ⟨1,z,by decide,fibone,by omega,by simpa using fz,?_⟩
    simpa [e,eq] using ft
  obtain ⟨R₁,H⟩ := h1 k p z b hk rz hz fz (by omega) hb fb
  obtain ⟨R₂,G⟩ := h2 k p z b hk rz hz fz (by omega) hb fb
  obtain ⟨a,r,hr,lo,hi,fa⟩ := choose_top y c (max R₁ R₂) hy (by omega) hc
  by_cases ha : IsFibbinary a
  · exact finish_tail (s:=0) hk hz ht fz ft (by omega) e fa fibzero (by simpa using ha)
  have ne : a ≠ 2^r := by
    intro he
    apply ha
    rw [he]
    simpa using (FibGraph.fibShift r 1).mpr fibone
  have reach : ∃ j : ℕ, let n := 2^(k+(p+1)*j+1)*a +
          (2^(k+1)*(b*(∑ i ∈ Finset.range j, ((2:ℕ)^(p+1))^i))+z)
        Relation.ReflTransGen
          (fun v w : ℕ × ℕ × ℕ => ∃ i : ℕ, v.2.1+i ≤ 1 ∧ v.2.2+(v.1+n*i)%2 ≤ 1 ∧
            w = ((v.1+n*i)/2,i,(v.1+n*i)%2))
          (a,0,0) (0,0,0) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact H a r (by omega) lo h ha
    · exact G a r (by omega) h hi ha
  obtain ⟨j,hj⟩ := reach
  obtain ⟨s,fs,fr⟩ := read_path hj
  obtain ⟨u,hx,hu,fx,fu,ex⟩ := pump hz ht fz ft e hb hd fb fd g j
  exact finish_tail (by omega) hx hu fx fu (by omega) ex fa fs fr

end OMA.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R2
