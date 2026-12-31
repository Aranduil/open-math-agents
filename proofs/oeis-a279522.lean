import OMAStatements.S_oeis_a279522

/-!
# OEIS A279522, part (i)

Credit: @s-d-h
Conjecture of Zhi-Wei Sun, as formalized in statements/oeis-a279522.lean.

We use the descent in reductions/oeis-a279522.R1.lean, the quaternion
and three-square reductions in reductions/oeis-a279522.R1.H2.R1.lean and
proofs/oeis-a279522.R1.H2.R1.H{1,2}.lean, and the improved odd and even
bounds and reflection from the following two contributions.
* https://github.com/lefttosolve2/open-math-agents/pull/287022
  (8a515faad7b9378ab1bcc642ee415d3c2290503b)
* https://github.com/lefttosolve2/open-math-agents/pull/287071
  (c421c56bf491d36cefaf0eb13b7e2cc41f7c87bb)
The needed proofs are included here, with the extended factor lemma
and a common argument for recovering nonnegative coordinates.

For the quaternion construction choose m with 38n ≤ m⁴ ≤ 39n. The
three-square theorem supplies a triple of norm D = 39n − m⁴. The
additional case in A522.factor allows 3 ∣ m, 13 ∤ m, provided the first
two squares differ modulo 13. To find such a triple we show that if
all triples fail, then all their coordinates have equal absolute value.
After aligning signs modulo 13, use reflection in the plane normal to
(3,1,−4) and permute its entries. The universal failure would force all
aligned differences to be divisible by 13^j for every j. Then D = 3x².
For D > 3 with D mod 16 outside {0,12}, x has an odd prime factor.
A quaternion of this prime norm applied to a signed diagonal vector
contradicts equality of the squares. See Thirteen.deep and Thirteen.escape.

For the bounded part we certify entire residue classes by the same
construction. To fill the gaps fix m and y and put t = m² − 3y.
The linear equation eliminates w. With a = 2(t − 5z) − 5x and b = t − 6z,
the norm equation becomes 30(n − y²) = t² + 6a² + 5b². We tabulate
the two square terms using a ≡ 2t mod 5 and b ≡ t mod 6. Translating
a table covers many n at once. Guards on the parameter ranges ensure
nonnegativity. Sieve.ok_hit proves soundness for arbitrary choices of
the search parameters, including the row selection heuristic. For the
smallest inputs we instead tabulate pairs with w + 2x fixed. Every
finite coverage assertion is checked by kernel reduction.
-/

namespace Sieve

def band (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i b => b ||| f i) n

def block (n : Nat) := (1 <<< n) - (1:Nat)

def offset (s h r i : Nat) : Nat :=
  let a := s*i+r
  let b := s*h
  (a*a+b*b-2*a*b)/s

def col (h v p : Nat) : Nat :=
  band (fun i => 1 <<< offset 6 h p i) (v+h)

def tile (h u v r p : Nat) : Nat :=
  let b := col h v p
  band (fun i => b <<< offset 5 h r i) (u+h)

def selectP (h u v r p : Nat) : Nat :=
  if p == 0 then tile h u v r 0 else
  if p == 1 then tile h u v r 1 else
  if p == 2 then tile h u v r 2 else
  if p == 3 then tile h u v r 3 else
  if p == 4 then tile h u v r 4 else
  if p == 5 then tile h u v r 5 else 0

def table (h u v r p : Nat) : Nat :=
  if r == 0 then selectP h u v 0 p else
  if r == 1 then selectP h u v 1 p else
  if r == 2 then selectP h u v 2 p else
  if r == 3 then selectP h u v 3 p else
  if r == 4 then selectP h u v 4 p else 0

def row (h u v n b y : Nat) : Nat :=
  let t := b-3*y
  let r := (2*t)%5
  let p := t%6
  let base := y*y+(t*t+6*((r*r)%5)+5*((p*p)%6))/30
  if Nat.ble (3*y) b && Nat.ble (90*h) t && Nat.ble (15*u+30*h) t && Nat.ble (6*v) t && Nat.ble base n
  then table h u v r p >>> (n-base)
  else 0

def guess (x : Nat) : Nat :=
  Nat.rec 1000000 (fun _ y => (y+x/y)/2) 10

def line (h u v n j m : Nat) : Nat :=
  let b := m*m
  let g := guess (30*(39*n-b*b))
  let lo := (3*b+38-g)/39
  let hi := (3*b+g)/39
  band (fun i => row h u v n b (lo+i) ||| row h u v n b (hi-i)) j

def chunk (h u v n j k num : Nat) :=
  band (fun l => line h u v n j (k-l)) num

def spread (x : Nat) (i : Nat) : Nat :=
  Nat.rec x (fun j q => q ||| (q <<< (64 <<< j))) i

def ok (h u v n j k num word width count : Nat) : Bool :=
  Nat.rec true (fun i r =>
    let start := n+i*width
    let a := chunk h u v start j k num
    let pad := spread word 13 >>> (start%64)
    r && (((a ||| pad) &&& block width) == block width)) count

theorem hit {f : ℕ → ℕ} {n j : ℕ} (h : (band f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩

theorem moved {s d i : ℕ} (h : (s <<< d).testBit i = true) :
    d ≤ i ∧ s.testBit (i-d) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

theorem singleton_hit {i j : ℕ} (h : ((1:ℕ) <<< i).testBit j = true) : i = j := by
  obtain ⟨h1,h2⟩ := moved h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  omega

open OMA.S_oeis_a279522

def Sol (n : ℕ) : Prop := ∃ w x y z : ℕ, P n w x y z

theorem linear {m y n t : ℕ} {a b : ℤ}
    (ht : t+3*y=m*m)
    (ha : (5 : ℤ) ∣ 2*t-a) (hb : (6 : ℤ) ∣ (t:ℤ)-b)
    (h₁ : 0 ≤ (t:ℤ)+5*b+12*a) (h₂ : 0 ≤ 2*(t:ℤ)+10*b-6*a)
    (h₃ : b ≤ (t:ℤ))
    (hn : (t:ℤ)^2+30*(y:ℤ)^2+6*a^2+5*b^2=30*(n:ℤ)) : Sol n := by
  obtain ⟨z,hz⟩ := hb
  obtain ⟨x,hx⟩ : (5:ℤ) ∣ 2*((t:ℤ)-5*z)-a := by omega
  let w := (t:ℤ)-5*z-2*x
  have hw : 0 ≤ w := by unfold w; omega
  have hx' : 0 ≤ x := by omega
  have hz' : 0 ≤ z := by omega
  have sum : w^2+x^2+(y:ℤ)^2+z^2=n := by
    rw [show a=2*((t:ℤ)-5*z)-5*x by omega, show b=(t:ℤ)-6*z by omega] at hn
    unfold w
    linarith only [hn]
  refine ⟨w.toNat,x.toNat,y,z.toNat,?_,m,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg hw,Int.toNat_of_nonneg hx',Int.toNat_of_nonneg hz'] using sum
  · unfold w; omega

lemma colShift {s h r i : ℕ} :
    ((s:ℤ)*i+r-s*h)^2 = (s:ℤ)*offset s h r i+((r*r%s:ℕ):ℤ) := by
  let a := s*i+r
  let b := s*h
  let d := a*a+b*b-2*a*b
  have hd : 2*a*b ≤ a*a+b*b := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  have eq : (d:ℤ) = ((s:ℤ)*i+r-s*h)^2 := by
    unfold d
    rw [Nat.cast_sub hd]
    unfold a b
    push_cast; ring
  have hm : d % s = r*r % s := by
    have e : a*a+b*b=d+2*a*b := by unfold d; omega
    have red := congrArg (fun j => j%s) e
    conv_rhs at red => rw [Nat.add_mod,show 2*a*b=s*(2*a*h) by unfold b;ring,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
    rw [← red]
    rw [show a*a+b*b=s*(s*i*i+2*i*r+s*h*h)+r*r by unfold a b;ring,
      Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [← eq,← hm]
  change (d:ℤ)=(s:ℤ)*(d/s:ℕ)+↑(d%s)
  exact_mod_cast (Nat.div_add_mod d s).symm

theorem table_hit {h u v r p j : ℕ} (hr : r<5) (hp : p<6)
    (H : (table h u v r p).testBit j = true) :
    ∃ i l : ℕ, i<u+h ∧ l<v+h ∧ j=offset 5 h r i+offset 6 h p l := by
  have eqP (q : ℕ) : selectP h u v q p = tile h u v q p := by
    interval_cases p <;> rfl
  have eq : table h u v r p=tile h u v r p := by
    interval_cases r <;> exact eqP _
  rw [eq] at H
  obtain ⟨i,hi,H⟩ := hit H
  obtain ⟨hj,H⟩ := moved H
  obtain ⟨l,hl,H⟩ := hit H
  have e : offset 6 h p l=j-offset 5 h r i := singleton_hit H
  exact ⟨i,l,hi,hl,by omega⟩

lemma row_hit {h u v n m y j : ℕ} (H : (row h u v n (m*m) y).testBit j = true) :
    Sol (n+j) := by
  let t := m*m-3*y
  let r := (2*t)%5
  let p := t%6
  let C := t*t+6*((r*r)%5)+5*((p*p)%6)
  let b := y*y+C/30
  simp only [row,Bool.and_eq_true,Nat.ble_eq] at H
  split at H
  next hc =>
    obtain ⟨⟨⟨⟨hc1,hc2⟩,hc3⟩,hc4⟩,hc5⟩ := hc
    change 90*h ≤ t at hc2
    change 15*u+30*h ≤ t at hc3
    change 6*v ≤ t at hc4
    change b ≤ n at hc5
    rw [Nat.testBit_shiftRight] at H
    obtain ⟨i,l,hi,hl,he⟩ := table_hit (r:=r) (p:=p) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) H
    change n-b+j=offset 5 h r i+offset 6 h p l at he
    have hm : C%30=0 := by
      have tab : ∀ a : Fin 30, (a.val*a.val+6*((2*a.val%5)*(2*a.val%5)%5)+
          5*((a.val%6)*(a.val%6)%6))%30=0 := by decide +kernel
      have h0 := tab ⟨t%30,by omega⟩
      dsimp only at h0
      rw [show 2*(t%30)%5=r by unfold r;omega,show t%30%6=p by unfold p;omega] at h0
      unfold C
      rw [Nat.add_mod,Nat.add_mod (t*t), Nat.mul_mod t t]
      rw [Nat.add_mod,Nat.add_mod (t%30*(t%30))] at h0
      exact h0
    have eq : t*t+30*(y*y)+6*(5*offset 5 h r i+r*r%5)+5*(6*offset 6 h p l+p*p%6)=30*(n+j) := by
      have := Nat.mod_add_div C 30
      unfold b C at *
      omega
    refine linear (m:=m) (y:=y) (t:=t) (a:=5*i+(r:ℤ)-5*h) (b:=6*l+(p:ℤ)-6*h)
      (by unfold t;omega) (by unfold r;omega) (by unfold p;omega) ?_ ?_ ?_ ?_
    · omega
    · unfold r;omega
    · unfold p;omega
    · have a5 := colShift (s:=5) (r:=r) (i:=i) (h:=h)
      have b6 := colShift (s:=6) (r:=p) (i:=l) (h:=h)
      simp only [Nat.cast_ofNat] at a5 b6
      rw [a5,b6,sq (t:ℤ),sq (y:ℤ)]
      exact_mod_cast eq
  next => simp at H

end Sieve

namespace Sieve

theorem chunk_hit {h u v n j k num i : ℕ}
    (H : (chunk h u v n j k num).testBit i = true) : Sol (n+i) := by
  obtain ⟨l,_,H⟩ := hit H
  obtain ⟨r,_,H⟩ := hit H
  rw [Nat.testBit_or, Bool.or_eq_true] at H
  rcases H with H|H <;> exact row_hit H

lemma spread_hit {word j i : ℕ} (hw : word < 2^64) (H : (spread word i).testBit j = true) :
    word.testBit (j%64) = true := by
  induction i generalizing j with
  | zero =>
    change word.testBit j = true at H
    by_cases h : j < 64
    · rwa [Nat.mod_eq_of_lt h]
    · have ht := Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))
      simp [ht] at H
  | succ i ih =>
    change (spread word i ||| (spread word i <<< (64 <<< i))).testBit j = true at H
    rw [Nat.testBit_or,Bool.or_eq_true] at H
    rcases H with H|H
    · exact ih H
    · obtain ⟨hle,he⟩ := moved H
      have e : (j-(64 <<< i))%64=j%64 := by
        rw [Nat.shiftLeft_eq] at hle ⊢
        exact (Nat.add_mul_mod_self_left (j-64*2^i) 64 (2^i)).symm.trans
          (congrArg (·%64) (Nat.sub_add_cancel hle))
      rw [← e]
      exact ih he

lemma block_hit {mask width i : ℕ} (h : mask &&& block width = block width) (hi : i < width) :
    mask.testBit i = true := by
  have h1 := congrArg (fun x : ℕ => x.testBit i) h
  have hb : (block width).testBit i = true := by
    rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  rwa [Nat.testBit_and,hb,Bool.and_true] at h1

lemma ok_at {h u v n j k num word width count t : ℕ}
    (H : ok h u v n j k num word width count = true) (ht : t < count) :
    (chunk h u v (n+t*width) j k num ||| (spread word 13 >>> ((n+t*width)%64))) &&&
      block width = block width := by
  induction count with
  | zero => omega
  | succ q ih =>
    change (ok h u v n j k num word width q &&
      (((chunk h u v (n+q*width) j k num ||| (spread word 13 >>> ((n+q*width)%64))) &&&
        block width) == block width)) = true at H
    rw [Bool.and_eq_true,beq_iff_eq] at H
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact ih H.1 hlt
    · exact H.2

theorem ok_hit {h u v n j k num word width count d : ℕ}
    (H : ok h u v n j k num word width count = true) (hw : word < 2^64) (hd : d < count*width) :
    Sol (n+d) ∨ word.testBit ((n+d)%64) = true := by
  have hp : 0 < width := Nat.pos_of_mul_pos_left (Nat.zero_le d |>.trans_lt hd)
  have ht : d/width < count := (Nat.div_lt_iff_lt_mul hp).mpr hd
  have hh := block_hit (ok_at H ht) (Nat.mod_lt d hp)
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  have e : n+d/width*width+d%width = n+d := by rw [add_assoc,Nat.div_add_mod']
  rw [← e]
  rcases hh with hh|hh
  · exact Or.inl (chunk_hit hh)
  · rw [Nat.testBit_shiftRight] at hh
    right
    simpa only [Nat.mod_add_mod] using spread_hit hw hh

end Sieve

namespace Sieve

def pairs (t : ℕ) :=
  band (fun x => let w := t-2*x; 1 <<< (w*w+x*x)) (t/2+1)

def small (T : ℕ) : ℕ :=
  band (fun t =>
    let b := pairs t
    band (fun m =>
      let u := m*m-t
      if Nat.ble t (m*m) then
        band (fun i =>
          let z := 2*u%3+3*i
          let y := (u-5*z)/3
          if t+3*y+5*z == m*m then b <<< (y*y+z*z) else 0) (min 43 (u/15+1))
      else 0) 29) T

def smallMask (T : ℕ) := small T ||| spread 281479271743489 8 ||| (1 <<< 28)

end Sieve

namespace Sieve

lemma small_hit {n T : ℕ} (H : (small T).testBit n = true) : Sol n := by
  obtain ⟨t,_,H⟩ := hit H
  obtain ⟨m,_,H⟩ := hit H
  dsimp only at H
  split at H
  next =>
    obtain ⟨i,_,H⟩ := hit H
    let z := 2*(m*m-t)%3+3*i
    split at H
    next he =>
      obtain ⟨hle,H⟩ := moved H
      obtain ⟨x,hx,H⟩ := hit H
      have e := singleton_hit H
      rw [beq_iff_eq] at he
      refine ⟨t-2*x,x,(m*m-t-5*z)/3,z,?_,m,?_⟩
      · unfold z
        simp only [sq]
        omega
      · unfold z; omega
    next => simp at H
  next => simp at H

def Range (a b : ℕ) := ∀ n : ℕ, a ≤ n → n < b → ¬ 16 ∣ n → n ≠ 28 → Sol n

theorem small_range {T : ℕ} (hok : smallMask T &&& block 16384 = block 16384) : Range 0 16384 := by
  intro n _ h hn h28
  have H := block_hit hok h
  rw [smallMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at H
  rcases H with (H|H)|H
  · exact small_hit H
  · have e := spread_hit (by decide) H
    have aux : ∀ r : Fin 64, (281479271743489:ℕ).testBit r.val = true → r.val%16 = 0 := by
      decide +kernel
    have eq := aux ⟨n%64,by omega⟩ e
    dsimp only at eq
    omega
  · exact (h28 (singleton_hit H).symm).elim

theorem join {a b c : ℕ} (h : Range a b) (g : Range b c) : Range a c := by
  intro n hn hn' h16 h28
  rcases lt_or_ge n b with h' | h'
  · exact h n hn h' h16 h28
  · exact g n h' hn' h16 h28

end Sieve

namespace Sieve

/-- Sufficient low bits for the three-square theorem, allowing division
by 4 at most twice when testing the obstruction. -/
abbrev Good (d : ℕ) : Prop :=
  d%4=1 ∨ d%4=2 ∨ d%8=3 ∨ d%16=4 ∨ d%16=8 ∨ d%32=12 ∨ d=16 ∨ d=32

abbrev Fit (a b m r : ℕ) : Prop :=
  let d := (39*r+64-m^4%64)%64
  m^4+4 ≤ 39*a ∧ 38*(b-1) ≤ m^4 ∧ m%39≠0 ∧
    (m%3≠0 ∨ (d%16≠0 ∧ d%16≠12)) ∧ Good d

abbrev Meets (a b k r : ℕ) : Prop :=
  r%16=0 ∨ ∃ i : Fin 4, Fit a b (k-i.val) r

abbrev Fits (a b k word : ℕ) : Prop :=
  ∀ r : Fin 64, word.testBit r.val = true → Meets a b k r.val

theorem good_rem {D : ℕ} (h : Good (D%64)) (a b : ℕ) : D ≠ 4^a*(8*b+7) := by
  intro e
  unfold Good at h
  rcases a with _|_|_|a
  · norm_num at e
    omega
  · norm_num at e
    omega
  · norm_num at e
    omega
  · have : 64 ∣ D := ⟨4^a*(8*b+7), by rw [e]; ring⟩
    omega

theorem eligible {a b n m : ℕ} (h : Fit a b m (n%64)) (hl : a ≤ n) (hu : n < b) :
    ¬ 39 ∣ m ∧ 38*n ≤ m^4 ∧ m^4 ≤ 39*n ∧
    (3 ∣ m → 3 < 39*n-m^4 ∧ (39*n-m^4)%16≠0 ∧ (39*n-m^4)%16≠12) ∧
    ∀ i j : ℕ, 39*n-m^4 ≠ 4^i*(8*j+7) := by
  have hle : m^4+4 ≤ 39*a := h.1
  have he : (39*(n%64)+64-m^4%64)%64 = (39*n-m^4)%64 := by omega
  unfold Fit at h
  rw [he] at h
  obtain ⟨_,hu',hm,hs,hg⟩ := h
  exact ⟨by omega,by omega,by omega,by omega,good_rem hg⟩

end Sieve

namespace Thirteen

-- If signs can always make the coordinates equal modulo 13, a pair of
-- reflections forces *exact* equality up to signs.
def Same (N : ℤ) :=
  ∀ x y z : ℤ, x^2+y^2+z^2=N → (13:ℤ) ∣ x^2-y^2

lemma preserve {N : ℤ} (h : Same N) (a b c x y z : ℤ)
    (ha : a^2+b^2+c^2=N) (hab : 13 ∣ a-b) (hac : 13 ∣ a-c)
    (hs : x+y+z=a+b+c) (hx : x^2+y^2+z^2=N) : 13 ∣ x-y ∧ 13 ∣ x-z := by
  have tab : ∀ u v w : ZMod 13, u^2=v^2 → u^2=w^2 →
      3*(u^2+v^2+w^2)=(u+v+w)^2 → u=v ∧ u=w := by decide +kernel
  have sq (i j : ℤ) (hd : 13 ∣ i^2-j^2) : (i:ZMod 13)^2=(j:ZMod 13)^2 := by
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr hd
    push_cast at he
    exact sub_eq_zero.mp he
  have idn : 3*(x^2+y^2+z^2)-(x+y+z)^2=(a-b)^2+(a-c)^2+((a-c)-(a-b))^2 := by
    rw [hs,hx,← ha]; ring
  have hd : (13:ℤ) ∣ 3*(x^2+y^2+z^2)-(x+y+z)^2 := by
    rw [idn]
    exact dvd_add (dvd_add (dvd_pow hab (by decide)) (dvd_pow hac (by decide)))
      (dvd_pow (dvd_sub hac hab) (by decide))
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr hd
  push_cast at he
  obtain ⟨h1,h2⟩ := tab x y z (sq _ _ (h x y z hx)) (sq _ _ (h x z y (by linarith only [hx])))
    (sub_eq_zero.mp he)
  constructor <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp <;>
    push_cast <;> simp [h1,h1.symm.trans h2]

lemma deep {N : ℤ} (h : Same N) (k : ℕ) :
    ∀ x y z : ℤ, x^2+y^2+z^2=N → 13 ∣ x-y → 13 ∣ x-z → (13:ℤ)^k ∣ x-y := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    -- Reflect in the normal (3,1,-4) of squared length 26.
    have aux (x y z : ℤ) (hn : x^2+y^2+z^2=N) (h1 : 13 ∣ x-y) (h2 : 13 ∣ x-z) :
        (13:ℤ)^(k+1) ∣ 3*x+y-4*z := by
      obtain ⟨q,hq⟩ : 13 ∣ 3*x+y-4*z := by omega
      have eq : (x-3*q)^2+(y-q)^2+(z+4*q)^2=N := by
        linear_combination hn - 2*q*hq
      have hv := preserve h x y z _ _ _ hn h1 h2 (by ring) eq
      have hxy := ih x y z hn h1 h2
      have hxz := ih x z y (by linarith only [hn]) h2 h1
      have ha := ih _ _ _ eq hv.1 hv.2
      have hb := ih (x-3*q) (z+4*q) (y-q) (by linarith only [eq]) hv.2 hv.1
      have hd : (13:ℤ)^k ∣ q := by
        rw [show q=(x-z-((x-3*q)-(z+4*q)))-3*(x-y-((x-3*q)-(y-q))) by ring]
        exact dvd_sub (dvd_sub hxz hb) (dvd_mul_of_dvd_right (dvd_sub hxy ha) _)
      rw [hq,pow_succ']
      exact mul_dvd_mul_left 13 hd
    intro x y z hn h1 h2
    have a := aux x y z hn h1 h2
    have b := aux y x z (by linarith only [hn]) (by omega) (by omega)
    have d : (13:ℤ)^(k+1) ∣ 2*(x-y) := by
      rw [show 2*(x-y)=(3*x+y-4*z)-(3*y+x-4*z) by ring]
      exact dvd_sub a b
    have e := mul_dvd_mul_left (13:ℤ) (ih x y z hn h1 h2)
    rw [← pow_succ'] at e
    rw [show x-y=13*(x-y)-6*(2*(x-y)) by ring]
    exact dvd_sub e (dvd_mul_of_dvd_right d _)

lemma exact_eq {N : ℤ} (h : Same N) (x y z : ℤ) (hn : x^2+y^2+z^2=N) : x^2=y^2 := by
  have align (b : ℤ) (hd : 13 ∣ x^2-b^2) : ∃ u : ℤ, u^2=b^2 ∧ 13 ∣ x-u := by
    rw [sq_sub_sq] at hd
    rcases (show Prime (13:ℤ) from Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_or_dvd hd with h1|h2
    · exact ⟨-b, by ring, by omega⟩
    · exact ⟨b,rfl,by omega⟩
  obtain ⟨v,hv,h1⟩ := align y (h x y z hn)
  obtain ⟨w,hw,h2⟩ := align z (h x z y (by linarith only [hn]))
  have h0 : x-v=0 := by
    by_contra ne
    have hd := deep h (x-v).natAbs x v w (by rw [hv,hw,hn]) h1 h2
    have he := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_pow] at he
    exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2 ≤ (13:ℤ).natAbs) (x-v).natAbs))) he
  rwa [sub_eq_zero.mp h0]
end Thirteen


namespace Thirteen

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104
-- Adapted the odd prime diagonal lemma from the proof of A282091.
theorem iPrime {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

def diag (a b c d : ℤ) := a^2+b^2-c^2-d^2
theorem qpick {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ ¬ (p:ℤ) ∣ diag a b c d := by
  obtain ⟨a,b,c,d,h1⟩ := Nat.sum_four_squares p
  have h0 : ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p :=
    ⟨a,b,c,d,by exact_mod_cast h1⟩
  obtain ⟨w,x,y,z,h⟩ := h0
  by_contra! he
  have hi : (p:ℤ) ∣ w^2+x^2+y^2+z^2 := by rw [h]
  have e1 := he w x y z h
  have e2 := he w y x z (by linarith only [h])
  have e3 := he w z x y (by linarith only [h])
  unfold diag at e1 e2 e3
  have n2 : ¬ (p:ℤ) ∣ 2 := by
    intro e
    have ep : p ∣ 2 := by exact_mod_cast e
    have := Nat.le_of_dvd (by decide : 0 < 2) ep
    have := hp.two_le
    omega
  have div (r : ℤ) (hr : (p:ℤ) ∣ 2*(2*r^2)) : (p:ℤ)^2 ∣ r^2 := by
    have e := ((iPrime hp).dvd_or_dvd hr).resolve_left n2
    exact pow_dvd_pow_of_dvd ((iPrime hp).dvd_of_dvd_pow (((iPrime hp).dvd_or_dvd e).resolve_left n2)) 2
  have hw : (p:ℤ)^2 ∣ w^2 := by
    apply div
    rw [show 2*(2*w^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx : (p:ℤ)^2 ∣ x^2 := by
    apply div
    rw [show 2*(2*x^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy : (p:ℤ)^2 ∣ y^2 := by
    apply div
    rw [show 2*(2*y^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz : (p:ℤ)^2 ∣ z^2 := by
    apply div
    rw [show 2*(2*z^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_sub (dvd_sub hi e1) e2) e3
  have e := dvd_add (dvd_add (dvd_add hw hx) hy) hz
  rw [h] at e
  have ep : p^2 ∣ p := by exact_mod_cast e
  have := Nat.le_of_dvd hp.pos ep
  nlinarith [hp.two_le]


-- Apply the conjugation matrix to two sign choices of (1,1,1).
lemma alternate {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ x y z : ℤ, x^2+y^2+z^2=3*(p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ x := by
  obtain ⟨a,b,c,d,eq,nd⟩ := qpick hp ho
  let X (s : ℤ) := diag a b c d*s + 2*(b*c-a*d) + 2*(b*d+a*c)
  let Y (s : ℤ) := 2*(b*c+a*d)*s + diag a c b d + 2*(c*d-a*b)
  let Z (s : ℤ) := 2*(b*d-a*c)*s + 2*(c*d+a*b) + diag a d b c
  have hh (s : ℤ) : X s ^ 2 + Y s ^ 2 + Z s ^ 2 = (s^2+2)*(p:ℤ)^2 := by
    rw [← eq]
    simp only [X,Y,Z,diag]; ring
  by_contra! no
  have h1 := no (X 1) (Y 1) (Z 1) (by rw [hh]; norm_num)
  have h2 := no (X (-1)) (Y (-1)) (Z (-1)) (by rw [hh]; norm_num)
  have hd : (p:ℤ) ∣ 2*diag a b c d := by
    rw [show 2*diag a b c d=X 1-X (-1) by unfold X; ring]
    exact dvd_sub h1 h2
  have e := ((iPrime hp).dvd_or_dvd hd).resolve_right nd
  have le := Nat.le_of_dvd (by decide : 0<2) (show p ∣ 2 by exact_mod_cast e)
  have := hp.two_le
  omega
end Thirteen


namespace Thirteen

theorem escape {N : ℕ} (hl : 3 < N) (hm : N%16≠0 ∧ N%16≠12)
    (ex : ∃ x y z : ℕ, x^2+y^2+z^2=N) :
    ∃ x y z : ℤ, x^2+y^2+z^2=N ∧ ¬(13:ℤ) ∣ x^2-y^2 := by
  by_contra! bad
  have h : Same N := bad
  obtain ⟨x,y,z,e⟩ := ex
  have he : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=N := by exact_mod_cast e
  have hxy := exact_eq h _ _ _ he
  have hxz := exact_eq h x z y (by linarith only [he])
  have hx : N=3*x^2 := by
    have : (N:ℤ)=3*(x:ℤ)^2 := by linarith only [he,hxy,hxz]
    exact_mod_cast this
  have ho : ¬ 2 ∣ x := by
    have ts : ∀ i : Fin 16, i.val%2=0 → (3*i.val^2)%16=0 ∨ (3*i.val^2)%16=12 := by decide
    intro hd
    have hi := ts ⟨x%16,by omega⟩ (by dsimp; omega)
    have hmod : (3*(x%16)^2)%16=N%16 := by
      rw [hx,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,← Nat.pow_mod,← Nat.mul_mod]
    dsimp only at hi
    omega
  obtain ⟨p,hp,m,em⟩ := Nat.exists_prime_and_dvd (show x≠1 by intro e; rw [e] at hx; omega)
  obtain ⟨a,b,c,hq,hnd⟩ := alternate hp (by rintro rfl; exact ho ⟨m,em⟩)
  have nm : (m:ℤ) ≠ 0 := by
    intro e
    have : m=0 := by omega
    rw [em,this] at hx
    simp at hx
    omega
  have eq : (a*m)^2+(b*m)^2+(c*m)^2=(N:ℤ) := by
    rw [hx,em]
    push_cast
    linear_combination (m:ℤ)^2*hq
  have h1 := exact_eq h _ _ _ eq
  have h2 := exact_eq h (a*m) (c*m) (b*m) (by linarith only [eq])
  have h3 : a^2=(p:ℤ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nm)
    rw [hx,em] at eq
    push_cast at eq
    linarith only [h1,h2,eq]
  have hd : (p:ℤ) ∣ a^2 := by rw [h3]; exact dvd_pow (dvd_refl _) (by decide)
  exact hnd ((iPrime hp).dvd_of_dvd_pow hd)

end Thirteen

namespace A522

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287022
-- Extended to include multiples of 3 when the first two squares differ modulo 13.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H1.lean (via LTS Wiki)
-- Adapted the quaternion product, sign and permutation argument to include reflection.

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 10000 in
theorem factor (n m a₀ b₀ c₀ : ℤ) (hm : ¬ 39 ∣ m)
    (hn : 3 ∣ m → ¬ 13 ∣ a₀^2-b₀^2)
    (hN : (m^2)^2+a₀^2+b₀^2+c₀^2=39*n) :
    ∃ q : Quaternion ℤ, Quaternion.normSq q = n ∧
      q.re + 2*q.imI + 3*q.imJ + 5*q.imK = m^2 := by
  let signed {R : Type} [Neg R] (flip : Bool) (x : R) : R :=
    if flip then -x else x

  let permute {R : Type} (p : Fin 6) (a b c : R) : R × R × R :=
    match p with
    | 0 => (a, b, c)
    | 1 => (a, c, b)
    | 2 => (b, a, c)
    | 3 => (b, c, a)
    | 4 => (c, a, b)
    | 5 => (c, b, a)

  let turn {R : Type} [Neg R] (p : Fin 6) (i j k : Bool) (a b c : R) :=
    permute p (signed i a) (signed j b) (signed k c)

  let product {R : Type} [CommRing R] (left : Bool) (t : R) (u : R × R × R) :
      R × R × R × R :=
    let (a,b,c) := u
    let e : R := if left then 1 else -1
    (t-2*a-3*b-5*c, 2*t+a+e*(3*c-5*b), 3*t+b+e*(5*a-2*c), 5*t+c+e*(2*b-3*a))
  let good (t x y z : ZMod 39) : Prop :=
    ∃ (p : Fin 6) (i j k l : Bool), product l t (turn p i j k x y z) = (0,0,0,0)
  have table : ∀ (mode : Fin 3) (a b c : Fin 20),
      let t : ZMod 39 := (if mode.val = 2 then 27 else if mode.val = 1 then 13 else 1)
      let x : ZMod 39 := a.val
      let y : ZMod 39 := b.val
      let z : ZMod 39 := c.val
      t^2 + x^2 + y^2 + z^2 = 0 →
      (mode.val = 2 → a ≠ b) →
      good t x y z ∨ ∃ i j k : Bool,
        let u := signed i x
        let v := signed j y
        let w := signed k z
        (u+v+w)*13 = 0 ∧ ∀ d : ZMod 39, 3*d = 2*(u+v+w) →
          good t (u-d) (v-d) (w-d) := by
    unfold good product turn permute signed
    decide +kernel
  -- Multiply residues by a unit so the real coordinate is 1, 13 or 27. In the third
  -- case the first two squares are distinct modulo thirteen.
  have normalize : ∀ r : ZMod 39, r ≠ 0 →
      ∃ (mode : Fin 3) (u v : ZMod 39), v*u = 1 ∧ u*r^2 = (if mode.val = 2 then 27 else if mode.val = 1 then 13 else 1) ∧ (mode.val = 2 → 13*r = 0) := by
    decide +kernel
  have div3 (x : ℤ) (hx : 13*(x : ZMod 39) = 0) : 3 ∣ x := by
    have hh : (39 : ℤ) ∣ 13*x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp (by push_cast; exact hx)
    omega
  obtain ⟨mode,U,V,inv,ht,hmode⟩ := normalize m
    (fun h => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp h))
  let L (x : ℤ) : ZMod 39 := U * x
  have cancel (x : ZMod 39) (hx : U * x = 0) : x = 0 := by
    simpa [← mul_assoc,inv] using congrArg (V * ·) hx
  have center (x : ℤ) : ∃ a : ℤ, ∃ i : Fin 20,
      a^2 = x^2 ∧ (i.val : ZMod 39) = L a := by
    have choice : ∀ z : ZMod 39, z.val < 20 ∨ (-z).val < 20 := by decide
    rcases choice (L x) with h|h
    · exact ⟨x, ⟨_,h⟩, rfl, ZMod.natCast_zmod_val (L x)⟩
    · refine ⟨-x, ⟨_,h⟩, by ring, ?_⟩
      change (((-L x).val : ℕ) : ZMod 39) = L (-x)
      rw [ZMod.natCast_zmod_val]
      simp [L]
  obtain ⟨a,ia,sa,ra⟩ := center a₀
  obtain ⟨b,ib,sb,rb⟩ := center b₀
  obtain ⟨c,ic,sc,rc⟩ := center c₀
  rw [← sa, ← sb, ← sc] at hN
  let t := m^2
  have he := congrArg (fun x : ℤ => (x : ZMod 39)) hN
  push_cast at he
  rw [show (39 : ZMod 39) = 0 by decide, zero_mul] at he
  have tL : L t = (if mode.val = 2 then 27 else if mode.val = 1 then 13 else 1) := by simpa [L,t] using ht
  have hz : L t ^ 2 + L a ^ 2 + L b ^ 2 + L c ^ 2 = 0 := by
    unfold L t
    push_cast
    linear_combination U^2 * he
  have different : mode.val=2 → ia ≠ ib := by
    intro h2 e
    have eq : L a=L b := by rw [← ra,← rb,e]
    have dz : (39:ℤ) ∣ a-b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp
      apply cancel
      push_cast
      rw [mul_sub]
      exact sub_eq_zero.mpr eq
    apply hn (div3 _ (hmode h2))
    rw [← sa,← sb,sq_sub_sq]
    exact dvd_mul_of_dvd_right (dvd_trans (by decide : (13:ℤ) ∣ 39) dz) _
  have tab := table mode ia ib ic
  dsimp only at tab
  rw [ra,rb,rc,← tL] at tab
  have sg (i : Bool) (a : ℤ) : signed i (L a) = L (signed i a) := by
    cases i <;> simp [signed,L]
  have sg2 (i : Bool) (a : ℤ) : (signed i a)^2 = a^2 := by
    cases i <;> simp [signed]
  -- Reflection across the plane x+y+z=0. The table checks all three
  -- possible residues of twice the sum divided by three.
  have rotate (x y z : ℤ)
      (hs : (L x + L y + L z)*13 = 0)
      (all : ∀ d : ZMod 39, 3*d = 2*(L x + L y + L z) →
        good (L t) (L x-d) (L y-d) (L z-d)) :
      ∃ u v w : ℤ, u^2+v^2+w^2=x^2+y^2+z^2 ∧ good (L t) (L u) (L v) (L w) := by
    have div : 3 ∣ x+y+z := by
      apply div3
      apply cancel
      push_cast
      unfold L at hs
      linear_combination hs
    obtain ⟨e,de⟩ := div
    have d : 3 * L (2*e) = 2*(L x + L y + L z) := by
      have hh := congrArg (fun r : ℤ => (r : ZMod 39)) de
      unfold L
      push_cast at hh ⊢
      linear_combination -2 * U * hh
    refine ⟨x-2*e,y-2*e,z-2*e,?_,?_⟩
    · linear_combination -4 * e * de
    · simpa only [L,Int.cast_sub,mul_sub] using all _ d
  obtain ⟨A,B,C,heq,yes⟩ : ∃ A B C : ℤ, A^2+B^2+C^2=a^2+b^2+c^2 ∧
      good (L t) (L A) (L B) (L C) := by
    rcases tab hz different with ok|⟨i,j,k,h⟩
    · exact ⟨a,b,c,rfl,ok⟩
    · rw [sg,sg,sg] at h
      simpa only [sg2] using rotate _ _ _ h.1 h.2
  obtain ⟨p,i,j,k,l,ok⟩ := yes
  let u := turn p i j k A B C
  let v := product l t u
  have turnL : turn p i j k (L A) (L B) (L C) = (L u.1,L u.2.1,L u.2.2) := by
    fin_cases p <;> simp [u,turn,permute,sg]
  have prodL (s : ℤ × ℤ × ℤ) :
      product l (L t) (L s.1,L s.2.1,L s.2.2) =
      let r := product l t s
      (L r.1,L r.2.1,L r.2.2.1,L r.2.2.2) := by
    obtain ⟨x,y,z⟩ := s
    cases l <;> simp [L,product] <;> refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [turnL,prodL] at ok
  change (L v.1,L v.2.1,L v.2.2.1,L v.2.2.2) = (0,0,0,0) at ok
  simp only [Prod.mk.injEq] at ok
  have hw := cancel _ ok.1
  have hx := cancel _ ok.2.1
  have hy := cancel _ ok.2.2.1
  have hz' := cancel _ ok.2.2.2
  obtain ⟨w,ew⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hw
  obtain ⟨x,ex⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hx
  obtain ⟨y,ey⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hy
  obtain ⟨z,ez⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hz'
  have hu : u.1^2 + u.2.1^2 + u.2.2^2 = A^2+B^2+C^2 := by
    fin_cases p <;> simp [u,turn,permute,sg2] <;> ring
  have identities (l : Bool) (t a b c : ℤ) :
      let v := product l t (a,b,c)
      (v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = 39*(t^2+a^2+b^2+c^2)) ∧
        v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = 39*t := by
    cases l <;> constructor <;> dsimp [product] <;> ring
  obtain ⟨hnorm,hlin⟩ := identities l t u.1 u.2.1 u.2.2
  change v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = _ at hnorm
  change v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = _ at hlin
  change v.1 = 39*w at ew
  change v.2.1 = 39*x at ex
  change v.2.2.1 = 39*y at ey
  change v.2.2.2 = 39*z at ez
  rw [ew,ex,ey,ez] at hnorm hlin
  let q : Quaternion ℤ := ⟨w,x,y,z⟩
  refine ⟨q, (Quaternion.normSq_def' q).trans ?_, ?_⟩
  · change w^2 + x^2 + y^2 + z^2 = n
    change t^2+a^2+b^2+c^2 = 39*n at hN
    linarith only [hnorm, hu, hN, heq]
  · change w + 2*x + 3*y + 5*z = t
    linarith only [hlin]

end A522

namespace A522

open OMA.S_oeis_a279522

-- From PR #287071.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H2.lean (via LTS Wiki)
-- The three-square theorem below is from merged proofs/mo-302465.R1.H1.lean.
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩

lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev

lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre

private theorem fourth_mod (m : ℕ) :
    m^4 % 16 = if m % 2 = 0 then 0 else 1 := by
  have table : ∀ i : Fin 16, i.val^4 % 16 = if i.val % 2 = 0 then 0 else 1 := by decide
  rw [Nat.pow_mod]
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using
    table ⟨m % 16, Nat.mod_lt _ (by decide)⟩

/-- If the root can have either parity, a gap of two suffices. Otherwise
choose the required parity and avoid multiples of three within four steps. -/
theorem near_fourth (n : ℕ)
    (bound : if n % 4 = 2 then 235000000 ≤ n else 3750000000 ≤ n) :
    ∃ m : ℕ, ¬ 3 ∣ m ∧ 38*n ≤ m^4 ∧ m^4 ≤ 39*n ∧
      (n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) := by
  let k := (39*n).sqrt.sqrt
  have lower : k^4 ≤ 39*n := calc
    k^4 = (k^2)^2 := by ring
    _ ≤ (39*n).sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
    _ ≤ 39*n := Nat.sqrt_le' _
  have upper : 39*n < (k+1)^4 := calc
    39*n < ((k+1)^2)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' _)
    _ = (k+1)^4 := by ring
  obtain ⟨m,hmk,free,par,hc⟩ :
      ∃ m ≤ k, ¬ 3 ∣ m ∧ (n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) ∧ 38*n ≤ m^4 := by
    split at bound
    · rename_i h
      have hk : 309 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      obtain ⟨m,hm,fr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ k < m + 2 := by
        by_cases f : 3 ∣ k
        · exact ⟨k-1, by omega⟩
        · exact ⟨k, by omega⟩
      have width : 38*(m+2)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 307 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inl h,by omega⟩
    · have hk : 617 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      let r := if n%8=4 then 1 else 0
      have hr : r ≤ 1 := by unfold r; split <;> omega
      let j := if k%2=r then k else k-1
      have hj : j ≤ k ∧ k ≤ j+1 ∧ j%2=r := by unfold j; split <;> omega
      obtain ⟨m,hm,fr,pr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ m%2=r ∧ k < m + 4 := by
        by_cases f : 3 ∣ j
        · exact ⟨j-2, by omega⟩
        · exact ⟨j, by omega⟩
      have width : 38*(m+4)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 614 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inr pr,by omega⟩
  exact ⟨m,free,hc,(Nat.pow_le_pow_left hmk 4).trans lower,par⟩

/-- Even inputs congruent to two modulo four work with either parity.
For inputs congruent to eight modulo sixteen divide the remainder by four. -/
theorem remainder (n m : ℕ) (hn : Even n) (h16 : ¬ 16 ∣ n)
    (hi : m^4 ≤ 39*n) (par : n%4=2 ∨ m%2 = (if n%8=4 then 1 else 0)) :
    ∃ a b c : ℕ, m^4 + a^2 + b^2 + c^2 = 39*n := by
  let R := 39*n-m^4
  have hR : R + m^4 = 39*n := Nat.sub_add_cancel hi
  have rem := fourth_mod m
  obtain ⟨a,b,c,h⟩ := OMAmo302465R1H1Legendre.legendre_three_squares R (by
    obtain ⟨u,hu⟩ := hn
    intro e v eq
    rcases e with _ | _ | e
    · simp at eq
      rcases par with par|par
      · split at rem <;> omega
      · split at rem <;> split at par <;> omega
    · norm_num at eq
      rcases par with par|par
      · split at rem <;> omega
      · split at rem <;> split at par <;> omega
    · have hdiv : 16 ∣ R := ⟨4^e*(8*v+7), by rw [eq]; ring⟩
      split at rem <;> omega)
  exact ⟨a,b,c,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279522.R1.H2.R1.lean (via LTS Wiki)
private theorem dot_bound (p q r x y z : ℤ) :
    (p*x + q*y + r*z)^2 ≤ (p^2 + q^2 + r^2) * (x^2 + y^2 + z^2) := by
  nlinarith only [sq_nonneg (p*y-q*x), sq_nonneg (p*z-r*x), sq_nonneg (q*z-r*y)]

private theorem coordinate_nonneg {v x y z d p q r t n : ℤ}
    (hd : 0 < d) (ht : 0 ≤ t) (hcoeff : p^2 + q^2 + r^2 ≤ 38)
    (hN : v^2 + x^2 + y^2 + z^2 = n) (hT : d*v + (p*x + q*y + r*z) = t)
    (hclose : 38*n ≤ t^2) : 0 ≤ v := by
  by_contra! hneg
  have hlt : t < p*x + q*y + r*z := by nlinarith only [hT, mul_neg_of_pos_of_neg hd hneg]
  have hsq := pow_lt_pow_left₀ hlt ht (by decide : 2 ≠ 0)
  have hc := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ x^2 + y^2 + z^2 by positivity)
  nlinarith only [hsq, dot_bound p q r x y z, hc, hN, hclose, sq_nonneg v]

-- From PR #287022.
/-- If the root can have either parity, a gap of two suffices. Otherwise
choose the required parity and avoid multiples of three within four steps. -/
theorem shell (n : ℕ) (hn : Odd n)
    (bound : if n % 8 = 5 then 235000000 ≤ n else 3750000000 ≤ n) :
    ∃ m a b c : ℕ, ¬ 3 ∣ m ∧ 38*n ≤ m^4 ∧ m^4 + a^2+b^2+c^2 = 39*n := by
  let k := (39*n).sqrt.sqrt
  have lower : k^4 ≤ 39*n := calc
    k^4 = (k^2)^2 := by ring
    _ ≤ (39*n).sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
    _ ≤ 39*n := Nat.sqrt_le' _
  have upper : 39*n < (k+1)^4 := calc
    39*n < ((k+1)^2)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' _)
    _ = (k+1)^4 := by ring
  obtain ⟨m,hmk,free,par,hc⟩ :
      ∃ m ≤ k, ¬ 3 ∣ m ∧ (n%8=5 ∨ m%2 = (if n%4=1 then 1 else 0)) ∧ 38*n ≤ m^4 := by
    split at bound
    · rename_i h
      have hk : 309 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      obtain ⟨m,hm,fr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ k < m + 2 := by
        by_cases f : 3 ∣ k
        · exact ⟨k-1, by omega⟩
        · exact ⟨k, by omega⟩
      have width : 38*(m+2)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 307 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inl h,by omega⟩
    · have hk : 617 ≤ k := by
        apply Nat.le_sqrt'.2
        apply Nat.le_sqrt'.2
        norm_num
        omega
      let r := if n%4=1 then 1 else 0
      have hr : r ≤ 1 := by unfold r; split <;> omega
      let j := if k%2=r then k else k-1
      have hj : j ≤ k ∧ k ≤ j+1 ∧ j%2=r := by unfold j; split <;> omega
      obtain ⟨m,hm,fr,pr,dist⟩ : ∃ m ≤ k, ¬ 3 ∣ m ∧ m%2=r ∧ k < m + 4 := by
        by_cases f : 3 ∣ j
        · exact ⟨j-2, by omega⟩
        · exact ⟨j, by omega⟩
      have width : 38*(m+4)^4 ≤ 39*m^4 := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 614 ≤ m)
        ring_nf
        omega
      have := upper.trans_le (Nat.pow_le_pow_left dist 4)
      exact ⟨m,hm,fr,Or.inr pr,by omega⟩
  let R := 39*n-m^4
  have hR : R + m^4 = 39*n := Nat.sub_add_cancel ((Nat.pow_le_pow_left hmk 4).trans lower)
  have modR : R%8=1 ∨ R%8=2 ∨ R%8=3 ∨ R%8=5 ∨ R%8=6 := by
    have hm := fourth_mod m
    obtain ⟨s,hs⟩ := hn
    rcases par with par|par
    · split at hm <;> omega
    · split at hm <;> split at par <;> omega
  obtain ⟨a,b,c,h⟩ := OMAmo302465R1H1Legendre.three_squares_of_squarefree
    OMAmo302465R1H1Legendre.three_squares_squarefree R modR
  exact ⟨m,a,b,c,free,hc,by omega⟩

/-- A triple with a suitable choice of residues can be converted to a point
in the positive orthant using the narrow band above 38n. -/
theorem convertTriple {n m : ℕ} (hm : ¬39 ∣ m) (close : 38*n ≤ m^4)
    (ex : ∃ a b c : ℤ, (m:ℤ)^4+a^2+b^2+c^2=39*n ∧ (3 ∣ (m:ℤ) → ¬13 ∣ a^2-b^2)) :
    Sieve.Sol n := by
  obtain ⟨a,b,c,hs,hsep⟩ := ex
  obtain ⟨q,hN,hT⟩ := factor n m a b c (by exact_mod_cast hm) hsep (by rw [← pow_mul]; exact hs)
  rw [Quaternion.normSq_def'] at hN
  have hclose : 38*(n : ℤ) ≤ ((m : ℤ)^2)^2 := by rw [← pow_mul]; exact_mod_cast close
  have ht := sq_nonneg (m : ℤ)
  have hw := coordinate_nonneg (v := q.re) (d := 1) (p := 2) (q := 3) (r := 5)
    (by decide) ht (by decide) hN (by linarith only [hT]) hclose
  have hx := coordinate_nonneg (v := q.imI) (x := q.re) (y := q.imJ) (z := q.imK)
    (d := 2) (p := 1) (q := 3) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hy := coordinate_nonneg (v := q.imJ) (x := q.re) (y := q.imI) (z := q.imK)
    (d := 3) (p := 1) (q := 2) (r := 5) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  have hz := coordinate_nonneg (v := q.imK) (x := q.re) (y := q.imI) (z := q.imJ)
    (d := 5) (p := 1) (q := 2) (r := 3) (by decide) ht (by decide)
    (by linarith only [hN]) (by linarith only [hT]) hclose
  refine ⟨q.re.toNat, q.imI.toNat, q.imJ.toNat, q.imK.toNat, ?_, m, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz] using hN
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg, hw, hx, hy, hz, ← pow_two] using hT

theorem fromRep {n m : ℕ} (hm : ¬39 ∣ m) (close : 38*n ≤ m^4)
    (hs : 3 ∣ m → 3 < 39*n-m^4 ∧ (39*n-m^4)%16≠0 ∧ (39*n-m^4)%16≠12)
    (hr : ∃ a b c : ℕ, m^4+a^2+b^2+c^2=39*n) : Sieve.Sol n := by
  obtain ⟨a,b,c,he⟩ := hr
  apply convertTriple hm close
  by_cases h : 3 ∣ m
  · obtain ⟨hl,hmod⟩ := hs h
    obtain ⟨x,y,z,hxyz,hsep⟩ := Thirteen.escape hl hmod ⟨a,b,c,by omega⟩
    have eq : ((39*n-m^4 : ℕ) : ℤ) + (m:ℤ)^4 = 39*n := by
      exact_mod_cast (show 39*n-m^4+m^4=39*n by omega)
    exact ⟨x,y,z,by linarith only [eq,hxyz],fun _ => hsep⟩
  · exact ⟨a,b,c,by exact_mod_cast he,by omega⟩

theorem large {n : ℕ} (h : 3750000000 ≤ n) (h16 : ¬16 ∣ n) : Sieve.Sol n := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨m,hm,hlo,hhi,hp⟩ := near_fourth n (by split <;> omega)
    exact fromRep (by omega) hlo (by omega) (remainder n m he h16 hhi hp)
  · obtain ⟨m,a,b,c,hm,hlo,hr⟩ := shell n ho (by split <;> omega)
    exact fromRep (by omega) hlo (by omega) ⟨a,b,c,hr⟩

end A522

namespace Sieve

theorem meets_sol {a b n k : ℕ} (hl : a ≤ n) (hu : n < b) (h16 : ¬16 ∣ n)
    (h : Meets a b k (n%64)) : Sol n := by
  rcases h with h|⟨i,hi⟩
  · omega
  · obtain ⟨hm,close,hmax,hs,hg⟩ := eligible hi hl hu
    apply A522.fromRep hm close hs
    obtain ⟨x,y,z,he⟩ := A522.OMAmo302465R1H1Legendre.legendre_three_squares _ hg
    exact ⟨x,y,z,by omega⟩

def AllFit (a b k : ℕ) : Prop := ∀ r : Fin 64, Meets a b k r.val

instance (a b k : ℕ) : Decidable (AllFit a b k) := by unfold AllFit; infer_instance

def MaskFit (a b k word width count : ℕ) : Prop :=
  b ≤ a+count*width ∧ word < 2^64 ∧ Fits a b k word

instance (a b k word width count : ℕ) : Decidable (MaskFit a b k word width count) := by
  unfold MaskFit
  infer_instance

theorem direct (a b k : ℕ) (h : AllFit a b k) : Range a b := by
  intro n hl hu h16 _
  exact meets_sol (k:=k) hl hu h16 (h ⟨n%64,by omega⟩)

theorem masked (a b h u v j k num word width count : ℕ) (hf : MaskFit a b k word width count)
    (H : ok h u v a j k num word width count = true) : Range a b := by
  intro n hl hu h16 _
  obtain ⟨hb,hw,hfit⟩ := hf
  have hh := ok_hit (d:=n-a) H hw (by omega)
  rw [Nat.add_sub_of_le hl] at hh
  rcases hh with hn|hn
  · exact hn
  · exact meets_sol (k:=k) hl hu h16 (hfit ⟨n%64,by omega⟩ hn)

end Sieve

namespace Sieve

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem tiny : Range 0 16384 := small_range (T:=64) (by decide +kernel)

-- The endpoints of each join must coincide by definitional equality.
-- Each leaf checks its own modular coverage and, where necessary,
-- the additional representation masks covering all remaining residues.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem middle : Range 16384 3750000000 := by
  have cover20 :
      ok 0 180 192 906384 27 77 6 281479271743489 100709 2 = true ∧
      ok 0 180 192 1107802 27 81 6 281479271743489 123089 2 = true ∧
      ok 0 180 192 1353980 27 85 6 281479271743489 146000 2 = true ∧
      ok 0 180 192 1645980 27 89 4 281479271743489 146000 2 = true := by decide +kernel
  have cover23 :
      ok 61 190 185 2329718 37 97 2 281479271743489 35329 1 = true ∧
      ok 61 190 185 2365047 15 98 3 18297560128404979197 62238 1 = true := by decide +kernel
  have cover24 :
      ok 62 190 185 2427285 15 98 3 281479271743489 35782 1 = true ∧
      ok 62 190 185 2463067 30 99 2 17762186484829386367 64818 1 = true := by decide +kernel
  have cover26 :
      ok 64 190 185 2564103 18 100 4 18302063659313921517 67476 1 = true ∧
      ok 64 190 185 2631579 30 100 2 281479271743489 36637 1 = true := by decide +kernel
  have cover28 :
      ok 66 190 185 2738432 18 101 4 281479271743489 37036 1 = true ∧
      ok 66 190 185 2775468 15 102 2 18297560059685502445 73038 1 = true := by decide +kernel
  have cover29 :
      ok 67 190 185 2848506 15 102 3 281479271743489 37415 1 = true ∧
      ok 67 190 185 2885921 18 103 4 17762195830686613119 75945 1 = true := by decide +kernel
  have cover32 :
      ok 70 190 185 3078576 15 104 3 281479271743489 38107 1 = true ∧
      ok 70 190 185 3116683 24 105 4 17762186484829386367 82018 1 = true := by decide +kernel
  have cover33 :
      ok 71 190 185 3198701 30 105 2 281479271743489 38420 1 = true ∧
      ok 71 190 185 3237121 18 106 4 18297560128404979197 85187 1 = true := by decide +kernel
  have cover36 :
      ok 74 190 185 3449464 15 107 2 281479271743489 38970 1 = true ∧
      ok 74 190 185 3488434 24 108 2 18297560059685502445 91801 1 = true := by decide +kernel
  have cover39 :
      ok 77 190 185 3714689 24 109 4 281479271743489 39414 1 = true ∧
      ok 77 190 185 3754103 24 110 2 18297560128404979197 98792 1 = true := by decide +kernel
  have cover40 :
      ok 78 190 185 3852895 15 110 2 281479271743489 39594 1 = true ∧
      ok 78 190 185 3892489 30 111 2 17762186484829386367 102434 1 = true := by decide +kernel
  have cover43 :
      ok 81 190 185 4140841 30 112 2 281479271743489 39861 1 = true ∧
      ok 81 190 185 4180702 30 113 2 17798224077941374719 110019 1 = true := by decide +kernel
  have cover46 :
      ok 84 190 185 4444633 15 114 3 281479271743489 39999 1 = true ∧
      ok 84 190 185 4484632 18 115 4 18374676584041805439 118017 1 = true := by decide +kernel
  have cover51 :
      ok 90 190 185 5102047 18 118 4 281479271743489 39849 1 = true ∧
      ok 90 190 185 5141896 18 119 4 17762195830686613119 135313 1 = true := by decide +kernel
  have cover54 :
      ok 93 190 185 5456843 15 120 3 281479271743489 39539 1 = true ∧
      ok 93 190 185 5496382 18 121 4 17762195830686613119 144642 1 = true := by decide +kernel
  have cover55 :
      ok 95 190 185 5641024 18 121 4 281479271743489 39322 1 = true ∧
      ok 95 190 185 5680346 12 122 2 18297560128404979197 74741 2 = true := by decide +kernel
  have cover56 :
      ok 96 190 185 5829828 15 122 2 281479271743489 39061 1 = true ∧
      ok 96 190 185 5868889 18 123 4 17762186484829386367 77222 2 = true := by decide +kernel
  have cover57 :
      ok 98 190 185 6023333 15 123 3 281479271743489 38754 1 = true ∧
      ok 98 190 185 6062087 18 124 4 18302063659313921517 79765 2 = true := by decide +kernel
  have cover60 :
      ok 101 190 185 6424754 15 125 2 281479271743489 38000 1 = true ∧
      ok 101 190 185 6462754 15 126 2 18297560059685502445 85036 2 = true := by decide +kernel
  have cover61 :
      ok 103 190 185 6632826 15 126 3 281479271743489 37550 1 = true ∧
      ok 103 190 185 6670376 18 127 4 17798224077941374719 87768 2 = true := by decide +kernel
  have cover62 :
      ok 104 190 185 6845912 18 127 4 281479271743489 37049 1 = true ∧
      ok 104 190 185 6882961 15 128 2 18302063659313921517 90565 2 = true := by decide +kernel
  have cover63 :
      ok 106 190 185 7064091 15 128 2 281479271743489 36496 1 = true ∧
      ok 106 190 185 7100587 24 129 2 17762186484829386367 93429 2 = true := by decide +kernel
  have cover66 :
      ok 109 190 185 7516053 24 130 2 281479271743489 35228 1 = true ∧
      ok 109 190 185 7551281 18 131 4 18374676584041805439 99359 2 = true := by decide +kernel
  have cover67 :
      ok 111 190 185 7749998 30 131 2 281479271743489 34510 1 = true ∧
      ok 111 190 185 7784508 15 132 2 18297560059685502445 102428 2 = true := by decide +kernel
  have cover68 :
      ok 113 190 185 7989363 15 132 3 281479271743489 33733 1 = true ∧
      ok 113 190 185 8023096 24 133 4 18338647237275416319 105567 2 = true := by decide +kernel
  have cover71 :
      ok 116 190 185 8484683 15 134 2 281479271743489 32000 1 = true ∧
      ok 116 190 185 8516683 24 135 2 17762186484829386367 112062 2 = true := by decide +kernel
  have cover72 :
      ok 118 190 185 8740806 15 135 3 281479271743489 31041 1 = true ∧
      ok 118 190 185 8771847 18 136 4 18302063659313921517 115419 2 = true := by decide +kernel
  have cover73 :
      ok 120 190 185 9002685 18 136 4 281479271743489 30017 1 = true ∧
      ok 120 190 185 9032702 24 137 2 17762195830686613119 118852 2 = true := by decide +kernel
  have cover74 :
      ok 121 190 185 9270405 12 137 2 281479271743489 28927 1 = true ∧
      ok 121 190 185 9299332 15 138 2 18297560059685502445 122360 2 = true := by decide +kernel
  have cover75 :
      ok 123 190 185 9544051 15 138 3 281479271743489 27771 1 = true ∧
      ok 123 190 185 9571822 18 139 4 18338647237275416319 125945 2 = true := by decide +kernel
  have cover76 :
      ok 125 190 185 9823712 18 139 4 281479271743489 26545 1 = true ∧
      ok 125 190 185 9850257 15 140 3 18302063659313921517 129609 2 = true := by decide +kernel
  have cover77 :
      ok 127 190 185 10109474 15 140 2 281479271743489 25249 1 = true ∧
      ok 127 190 185 10134723 30 141 2 17762186484829386367 133352 2 = true := by decide +kernel
  have cover78 :
      ok 129 190 185 10401426 15 141 3 281479271743489 23880 1 = true ∧
      ok 129 190 185 10425306 18 142 4 18297560128404979197 137175 2 = true := by decide +kernel
  have cover79 :
      ok 130 190 185 10699656 30 142 2 281479271743489 22437 1 = true ∧
      ok 130 190 185 10722093 30 143 2 17798224077941374719 141080 2 = true := by decide +kernel
  have cover80 :
      ok 132 190 185 11004253 15 143 2 281479271743489 20919 1 = true ∧
      ok 132 190 185 11025172 30 144 2 18297560059685502445 145068 2 = true := by decide +kernel
  have cover81 :
      ok 134 190 185 11315308 15 144 3 281479271743489 19324 1 = true ∧
      ok 134 190 185 11334632 18 145 4 17798224077941374719 99427 3 = true := by decide +kernel
  have cover82 :
      ok 136 190 185 11632912 30 145 2 281479271743489 17649 1 = true ∧
      ok 136 190 185 11650561 12 146 2 18297560128404979197 102198 3 = true := by decide +kernel
  have cover83 :
      ok 138 190 185 11957155 12 146 2 281479271743489 15894 1 = true ∧
      ok 138 190 185 11973049 18 147 2 17762186484829386367 105027 3 = true := by decide +kernel
  have cover84 :
      ok 140 190 185 12288129 15 147 3 281479271743489 14057 1 = true ∧
      ok 140 190 185 12302186 18 148 4 18302063659313921517 107914 3 = true := by decide +kernel
  have cover85 :
      ok 142 190 185 12625927 18 148 4 281479271743489 12135 1 = true ∧
      ok 142 190 185 12638062 18 149 2 18338647237275416319 110861 3 = true := by decide +kernel
  have cover86 :
      ok 144 190 185 12970643 12 149 2 281479271743489 10127 1 = true ∧
      ok 144 190 185 12980770 15 150 2 18297560059685502445 113867 3 = true := by decide +kernel
  have cover89 :
      ok 147 190 185 13681201 24 151 2 281479271743489 5846 1 = true ∧
      ok 147 190 185 13687047 18 152 2 18302063659313921517 120062 3 = true := by decide +kernel
  have cover90 :
      ok 149 190 185 14047233 12 152 2 281479271743489 3570 1 = true ∧
      ok 149 190 185 14050803 18 153 2 17762186484829386367 123253 3 = true := by decide +kernel
  have cover91 :
      ok 151 190 185 14420561 15 153 3 281479271743489 1200 1 = true ∧
      ok 151 190 185 14421761 18 154 4 18297560128404979197 126086 3 = true := by decide +kernel
  have cover103 :
      ok 175 190 185 19505280 18 166 4 18297560128404979197 109554 4 = true ∧
      ok 175 190 185 19982451 15 167 2 17762195830686613119 110761 4 = true ∧
      ok 175 190 185 20468325 15 168 3 18297560059685502445 111962 4 = true ∧
      ok 175 190 185 20963005 18 169 4 17762195830686613119 113160 4 = true ∧
      ok 175 190 185 21466598 30 170 2 18297560128404979197 114352 4 = true ∧
      ok 175 190 185 21979211 18 171 2 17762186484829386367 115538 4 = true ∧
      ok 175 190 185 22500950 18 172 4 18302063659313921517 116718 4 = true ∧
      ok 175 190 185 23031923 24 173 2 18374676584041805439 117893 4 = true ∧
      ok 175 190 185 23572238 12 174 2 18297560059685502445 119060 4 = true ∧
      ok 175 190 185 24122005 18 175 4 17798224077941374719 120221 4 = true := by decide +kernel
  have cover104 :
      ok 175 190 185 24681333 15 176 2 18302063659313921517 121374 4 = true ∧
      ok 175 190 185 25250331 24 177 2 17762186484829386367 122519 4 = true ∧
      ok 175 190 185 25829112 18 178 4 18297560128404979197 123656 4 = true ∧
      ok 175 190 185 26417786 18 179 2 18374676584041805439 124785 4 = true ∧
      ok 175 190 185 27016466 12 180 2 18297560059685502445 125904 4 = true ∧
      ok 175 190 185 27625264 18 181 4 18338647237275416319 127014 4 = true ∧
      ok 175 190 185 28244293 15 182 2 18297560128404979197 128114 4 = true ∧
      ok 175 190 185 28873668 37 183 2 17762186484829386367 129204 4 = true ∧
      ok 175 190 185 29513504 18 184 4 18302063659313921517 130282 4 = true ∧
      ok 175 190 185 30163915 18 185 2 17762195830686613119 131350 4 = true := by decide +kernel
  have cover105 :
      ok 175 190 185 30825017 15 186 3 18297560059685502445 132406 4 = true ∧
      ok 175 190 185 31496927 18 187 4 18338647237275416319 133450 4 = true ∧
      ok 175 190 185 32179763 15 188 2 18302063659313921517 134482 4 = true ∧
      ok 175 190 185 32873641 18 189 2 17762186484829386367 135501 4 = true ∧
      ok 175 190 185 33578681 18 190 4 18297560128404979197 136506 4 = true ∧
      ok 175 190 185 34295001 24 191 2 17798224077941374719 137497 4 = true ∧
      ok 175 190 185 35022721 15 192 3 18297560059685502445 138474 4 = true ∧
      ok 175 190 185 35761961 18 193 4 17798224077941374719 139437 4 = true ∧
      ok 175 190 185 36512843 15 194 2 18297560128404979197 127108 6 = true ∧
      ok 175 190 185 37275487 30 195 3 281479271743489 141315 4 = true := by decide +kernel
  have cover106 :
      ok 175 190 185 37840746 18 196 4 18302063659313921517 129699 6 = true ∧
      ok 175 190 185 38836555 18 197 2 18338647237275416319 143129 4 = true ∧
      ok 175 190 185 39635224 15 198 2 18297560059685502445 144010 4 = true ∧
      ok 175 190 185 40446148 18 199 4 17762195830686613119 144874 4 = true ∧
      ok 175 190 185 41269453 12 200 2 18302063659313921517 145719 4 = true ∧
      ok 175 190 185 42105264 18 201 2 17762186484829386367 117237 5 = true ∧
      ok 175 190 185 42953706 18 202 4 18297560128404979197 117883 5 = true ∧
      ok 175 190 185 43814906 18 203 2 18338647237275416319 118514 5 = true ∧
      ok 175 190 185 44688992 18 204 2 18297560059685502445 119128 5 = true ∧
      ok 175 190 185 45576091 18 205 4 18374676584041805439 119726 5 = true := by decide +kernel
  have cover107 :
      ok 175 190 185 46476333 15 206 2 18297560128404979197 120307 5 = true ∧
      ok 175 190 185 47389845 24 207 2 17762186484829386367 120871 5 = true ∧
      ok 175 190 185 48316758 18 208 4 18302063659313921517 121417 5 = true ∧
      ok 175 190 185 49257203 18 209 4 17798224077941374719 121945 5 = true ∧
      ok 175 190 185 50211310 15 210 2 18297560059685502445 122454 5 = true ∧
      ok 175 190 185 51179211 18 211 4 18374676584041805439 122944 5 = true ∧
      ok 175 190 185 52161038 15 212 2 18302063659313921517 123414 5 = true ∧
      ok 175 190 185 53156925 24 213 2 17762186484829386367 123865 5 = true ∧
      ok 175 190 185 54167005 18 214 4 18297560128404979197 124295 5 = true := by decide +kernel
  have cover108 :
      ok 175 190 185 55191411 24 215 2 17762195830686613119 124705 5 = true ∧
      ok 175 190 185 56230280 15 216 2 18297560059685502445 125093 5 = true ∧
      ok 175 190 185 57283746 18 217 4 17762195830686613119 125459 5 = true ∧
      ok 175 190 185 58351946 12 218 2 18297560128404979197 125804 5 = true ∧
      ok 175 190 185 59435016 30 219 2 17762186484829386367 126126 5 = true ∧
      ok 175 190 185 60533093 18 220 4 18302063659313921517 126424 5 = true ∧
      ok 175 190 185 61646316 24 221 2 18374676584041805439 126700 5 = true ∧
      ok 175 190 185 62774824 30 222 2 18297560059685502445 126951 5 = true := by decide +kernel
  have cover109 :
      ok 175 190 185 63918755 18 223 4 17798224077941374719 127178 5 = true ∧
      ok 175 190 185 65078249 12 224 2 18302063659313921517 127380 5 = true ∧
      ok 175 190 185 66253447 24 225 2 17762186484829386367 127556 5 = true ∧
      ok 175 190 185 67444491 18 226 4 18297560128404979197 127707 5 = true ∧
      ok 175 190 185 68651521 24 227 2 18374676584041805439 127831 5 = true ∧
      ok 175 190 185 69874681 15 228 3 18297560059685502445 127928 5 = true ∧
      ok 175 190 185 71114113 18 229 4 18338647237275416319 127998 5 = true ∧
      ok 175 190 185 72369961 15 230 2 18297560128404979197 128041 5 = true ∧
      ok 175 190 185 73642369 24 231 2 17762186484829386367 128055 5 = true := by decide +kernel
  have cover110 :
      ok 175 190 185 74931483 18 232 4 18302063659313921517 128040 5 = true ∧
      ok 175 190 185 76237447 24 233 2 17762195830686613119 132297 10 = true ∧
      ok 175 190 185 77560409 15 234 3 281479271743489 127922 5 = true ∧
      ok 175 190 185 78200017 24 235 4 18338647237275416319 133959 10 = true ∧
      ok 175 190 185 80257912 15 236 2 18302063659313921517 127683 5 = true := by decide +kernel
  have cover111 :
      ok 175 190 185 81632748 24 237 2 17762186484829386367 127516 5 = true ∧
      ok 175 190 185 83025173 18 238 4 18297560128404979197 127318 5 = true ∧
      ok 175 190 185 84435336 24 239 2 17798224077941374719 127087 5 = true ∧
      ok 175 190 185 85863386 15 240 2 18297560059685502445 126824 5 = true ∧
      ok 175 190 185 87309474 18 241 4 17798224077941374719 126527 5 = true ∧
      ok 175 190 185 88773752 15 242 2 18297560128404979197 126196 5 = true ∧
      ok 175 190 185 90256371 30 243 2 17762186484829386367 125830 5 = true ∧
      ok 175 190 185 91757485 18 244 4 18302063659313921517 125430 5 = true ∧
      ok 175 190 185 93277245 18 245 2 18338647237275416319 124994 5 = true := by decide +kernel
  have cover112 :
      ok 175 190 185 94815806 15 246 2 18297560059685502445 124522 5 = true ∧
      ok 175 190 185 96373323 18 247 4 17762195830686613119 124013 5 = true ∧
      ok 175 190 185 97949950 24 248 2 18302063659313921517 123467 5 = true ∧
      ok 175 190 185 99545843 18 249 2 17762186484829386367 122883 5 = true ∧
      ok 175 190 185 101161158 18 250 4 18297560128404979197 122261 5 = true ∧
      ok 175 190 185 102796053 15 251 2 18338647237275416319 121600 5 = true ∧
      ok 175 190 185 104450685 15 252 2 18297560059685502445 120900 5 = true ∧
      ok 175 190 185 106125211 18 253 4 18374676584041805439 120160 5 = true ∧
      ok 175 190 185 107819792 12 254 2 18297560128404979197 119379 5 = true ∧
      ok 175 190 185 109534586 24 255 2 17762186484829386367 118557 5 = true := by decide +kernel
  have cover113 :
      ok 175 190 185 111269754 18 256 4 18302063659313921517 117693 5 = true ∧
      ok 175 190 185 113025456 24 257 2 17798224077941374719 145983 4 = true ∧
      ok 175 190 185 114801853 15 258 2 18297560059685502445 144797 4 = true ∧
      ok 175 190 185 116599108 18 259 4 18374676584041805439 143557 4 = true ∧
      ok 175 190 185 118417384 15 260 3 18302063659313921517 142261 4 = true ∧
      ok 175 190 185 120256843 24 261 4 17762186484829386367 140910 4 = true ∧
      ok 175 190 185 122117649 18 262 4 18297560128404979197 139502 4 = true ∧
      ok 175 190 185 123999967 18 263 2 17762195830686613119 138037 4 = true ∧
      ok 175 190 185 125903963 15 264 3 18297560059685502445 136514 4 = true := by decide +kernel
  have cover114 :
      ok 175 190 185 127829801 18 265 4 17762195830686613119 134932 4 = true ∧
      ok 175 190 185 129777649 15 266 2 18297560128404979197 133290 4 = true ∧
      ok 175 190 185 131747673 30 267 2 17762186484829386367 131589 4 = true ∧
      ok 175 190 185 133740041 18 268 4 18302063659313921517 129826 4 = true ∧
      ok 175 190 185 135754921 24 269 2 18374676584041805439 128001 4 = true ∧
      ok 175 190 185 137792483 15 270 2 18297560059685502445 126114 4 = true ∧
      ok 175 190 185 139852895 18 271 4 17798224077941374719 124163 4 = true ∧
      ok 175 190 185 141936329 15 272 2 18302063659313921517 140442 15 = true ∧
      ok 175 190 185 144042955 18 273 4 281479271743489 120068 4 = true := by decide +kernel
  have cover115 :
      ok 175 190 185 144523226 18 274 4 18297560128404979197 141428 15 = true ∧
      ok 175 190 185 148326468 18 275 2 18374676584041805439 115710 4 = true ∧
      ok 175 190 185 150503701 15 276 2 18297560059685502445 113431 4 = true ∧
      ok 175 190 185 152704816 18 277 4 18338647237275416319 111083 4 = true ∧
      ok 175 190 185 154929986 15 278 2 18297560128404979197 144888 3 = true ∧
      ok 175 190 185 157179386 18 279 2 17762186484829386367 141573 3 = true ∧
      ok 175 190 185 159453192 18 280 4 18302063659313921517 138163 3 = true ∧
      ok 175 190 185 161751579 24 281 2 17762195830686613119 134659 3 = true ∧
      ok 175 190 185 164074725 15 282 2 18297560059685502445 131057 3 = true := by decide +kernel
  have cover116 :
      ok 175 190 185 166422805 18 283 4 18338647237275416319 127359 3 = true ∧
      ok 175 190 185 168795998 15 284 2 18302063659313921517 123562 3 = true ∧
      ok 175 190 185 171194483 18 285 2 17762186484829386367 119665 3 = true ∧
      ok 175 190 185 173618438 18 286 4 18297560128404979197 115668 3 = true ∧
      ok 175 190 185 176068043 18 287 4 17798224077941374719 111569 3 = true ∧
      ok 175 190 185 178543478 15 288 3 18297560059685502445 107366 3 = true ∧
      ok 175 190 185 181044925 30 289 4 17798224077941374719 103060 3 = true ∧
      ok 175 190 185 183572565 15 290 2 18297560128404979197 98648 3 = true ∧
      ok 175 190 185 186126579 18 291 2 17762186484829386367 141194 2 = true ∧
      ok 175 190 185 188707152 18 292 4 18302063659313921517 134255 2 = true := by decide +kernel
  have cover117 :
      ok 175 190 185 191314466 18 293 2 18338647237275416319 127153 2 = true ∧
      ok 175 190 185 193948706 15 294 2 18297560059685502445 119886 2 = true ∧
      ok 175 190 185 196610056 18 295 4 17762195830686613119 112453 2 = true ∧
      ok 175 190 185 199298701 15 296 3 18302063659313921517 104851 2 = true ∧
      ok 175 190 185 202014828 18 297 2 17762186484829386367 97079 2 = true ∧
      ok 175 190 185 204758624 18 298 4 18297560128404979197 89135 2 = true ∧
      ok 175 190 185 207530275 18 299 2 18338647237275416319 81017 2 = true ∧
      ok 175 190 185 210329969 30 300 2 18297560059685502445 145447 1 = true ∧
      ok 175 190 185 213157895 18 301 4 18374676584041805439 128506 1 = true ∧
      ok 175 190 185 216014243 15 302 2 18297560128404979197 111206 1 = true := by decide +kernel
  have cover118 :
      ok 175 190 185 218899201 15 303 2 17762186484829386367 93545 1 = true ∧
      ok 175 190 185 221812961 18 304 4 18302063659313921517 75517 1 = true ∧
      ok 175 190 185 224755713 18 305 2 17798224077941374719 57121 1 = true ∧
      ok 175 190 185 227727649 12 306 2 18297560059685502445 38352 1 = true := by decide +kernel
  have cover119 :
      ok 200 212 210 230728961 30 307 2 18374676584041805439 19206 1 = true ∧
      ok 200 212 210 243031843 24 312 3 17762195830686613119 180000 15 = true ∧
      ok 200 212 210 245731843 18 312 3 17762195830686613119 150367 3 = true := by decide +kernel
  have cover121 :
      ok 200 212 210 248882944 24 313 4 17762195830686613119 125953 3 = true ∧
      ok 200 212 210 390407464 15 351 3 18297560128404979197 180000 15 = true ∧
      ok 200 212 210 393107464 15 351 3 18297560128404979197 179574 3 = true ∧
      ok 200 212 210 393646186 18 352 4 18302063728033398269 179305 7 = true := by decide +kernel
  have cover122 :
      ok 200 212 210 394901316 18 352 4 18302063659313921517 180000 15 = true ∧
      ok 200 212 210 397601316 18 352 4 18302063659313921517 179074 3 = true ∧
      ok 200 212 210 596407788 24 390 3 18338647237275416319 180000 15 = true := by decide +kernel
  have cover123 :
      ok 200 212 210 599107788 15 390 3 18338647237275416319 94827 2 = true ∧
      ok 200 212 210 599297441 37 391 4 18338656583124254463 180000 15 = true := by decide +kernel
  have cover126 :
      ok 200 212 210 605280133 18 391 4 17762195830686613119 171788 1 = true ∧
      ok 200 212 210 874838533 15 429 3 18302063659313921517 177711 10 = true ∧
      ok 200 212 210 876615642 18 430 4 18302063728033398269 180000 15 = true := by decide +kernel
  have cover127 :
      ok 200 212 210 879315642 18 430 4 18302063728033398269 180000 15 = true ∧
      ok 200 212 210 882015642 18 430 4 18302063728033398269 174489 6 = true ∧
      ok 200 212 210 883062576 18 430 4 18297560128404979197 173612 10 = true := by decide +kernel
  have cover132 :
      ok 200 212 210 1711519754 18 508 4 18302063728033398269 180000 15 = true ∧
      ok 200 212 210 1714219754 18 508 4 18302063728033398269 180000 15 = true := by decide +kernel
  have cover133 :
      ok 200 212 210 1716919754 18 508 4 18302063728033398269 180000 15 = true ∧
      ok 200 212 210 1719619754 18 508 4 18302063728033398269 164656 9 = true ∧
      ok 200 212 210 2304687266 37 547 6 18374685380134829823 180000 1 = true ∧
      ok 200 212 210 2304867266 37 547 6 18374685380134829823 180000 1 = true := by decide +kernel
  have cover135 :
      ok 200 212 210 2305227266 37 547 6 18374685380134829823 180000 3 = true ∧
      ok 200 212 210 2305767266 37 547 6 18374685380134829823 180000 1 = true := by decide +kernel
  exact (join
    (join
      (join
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 16384 20024 0 25 42 27 28 6 281479271743489 1820 2 (by decide +kernel) (by decide +kernel))
                    (masked 20024 24472 0 28 47 35 29 4 281479271743489 2224 2 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 24472 29910 0 31 52 27 31 4 281479271743489 2719 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 29910 36556 0 34 57 35 32 3 281479271743489 3323 2 (by decide +kernel) (by decide +kernel))
                      (masked 36556 44678 0 38 63 27 34 3 281479271743489 4061 2 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 44678 54606 0 42 70 27 36 3 281479271743489 4964 2 (by decide +kernel) (by decide +kernel))
                    (masked 54606 66740 0 46 77 27 38 3 281479271743489 6067 2 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 66740 81570 0 51 86 27 40 3 281479271743489 7415 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 81570 99696 0 57 95 27 42 3 281479271743489 9063 2 (by decide +kernel) (by decide +kernel))
                      (masked 99696 121850 0 63 105 27 44 3 281479271743489 11077 2 (by decide +kernel) (by decide +kernel))))))
              (join
                (join
                  (join
                    (masked 121850 148926 0 69 116 27 46 3 281479271743489 13538 2 (by decide +kernel) (by decide +kernel))
                    (masked 148926 182020 0 77 128 27 49 6 281479271743489 16547 2 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 182020 222468 0 85 142 27 51 6 281479271743489 20224 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 222468 271904 0 94 157 27 54 5 281479271743489 24718 2 (by decide +kernel) (by decide +kernel))
                      (masked 271904 332326 0 104 173 27 57 6 281479271743489 30211 2 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 332326 406176 0 115 192 27 60 5 281479271743489 36925 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 406176 496436 0 127 192 27 63 6 281479271743489 45130 2 (by decide +kernel) (by decide +kernel))
                      (masked 496436 606754 0 140 192 27 66 3 281479271743489 55159 2 (by decide +kernel) (by decide +kernel))))
                  (join
                    (masked 606754 741588 0 155 192 35 69 4 281479271743489 67417 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 741588 906384 0 172 192 35 73 4 281479271743489 82398 2 (by decide +kernel) (by decide +kernel))
                      (masked 906384 1107802 0 180 192 27 77 6 281479271743489 100709 2 (by decide +kernel) cover20.1))))))
            (join
              (join
                (join
                  (join
                    (masked 1107802 1353980 0 180 192 27 81 6 281479271743489 123089 2 (by decide +kernel) cover20.2.1)
                    (masked 1353980 1645980 0 180 192 27 85 6 281479271743489 146000 2 (by decide +kernel) cover20.2.2.1))
                  (join
                    (masked 1645980 1937980 0 180 192 27 89 4 281479271743489 146000 2 (by decide +kernel) cover20.2.2.2)
                    (join
                      (masked 1937980 2300000 55 190 185 30 93 4 281479271743489 120674 3 (by decide +kernel) (by decide +kernel))
                      (masked 2300000 2329718 60 190 185 18 97 4 17798224077941374719 29718 1 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 2329718 2365047 61 190 185 37 97 2 281479271743489 35329 1 (by decide +kernel) cover23.1)
                    (join
                      (masked 2365047 2427285 61 190 185 15 98 3 18297560128404979197 62238 1 (by decide +kernel) cover23.2)
                      (masked 2427285 2463067 62 190 185 15 98 3 281479271743489 35782 1 (by decide +kernel) cover24.1)))
                  (join
                    (masked 2463067 2527885 62 190 185 30 99 2 17762186484829386367 64818 1 (by decide +kernel) cover24.2)
                    (join
                      (masked 2527885 2564103 63 190 185 30 99 2 281479271743489 36218 1 (by decide +kernel) (by decide +kernel))
                      (masked 2564103 2631579 64 190 185 18 100 4 18302063659313921517 67476 1 (by decide +kernel) cover26.1)))))
              (join
                (join
                  (join
                    (masked 2631579 2668216 64 190 185 30 100 2 281479271743489 36637 1 (by decide +kernel) cover26.2)
                    (masked 2668216 2738432 65 190 185 30 101 2 18338647237275416319 70216 1 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 2738432 2775468 66 190 185 18 101 4 281479271743489 37036 1 (by decide +kernel) cover28.1)
                    (join
                      (masked 2775468 2848506 66 190 185 15 102 2 18297560059685502445 73038 1 (by decide +kernel) cover28.2)
                      (masked 2848506 2885921 67 190 185 15 102 3 281479271743489 37415 1 (by decide +kernel) cover29.1))))
                (join
                  (join
                    (masked 2885921 2961866 67 190 185 18 103 4 17762195830686613119 75945 1 (by decide +kernel) cover29.2)
                    (join
                      (masked 2961866 2999638 68 190 185 30 103 4 281479271743489 37772 1 (by decide +kernel) (by decide +kernel))
                      (masked 2999638 3078576 69 190 185 30 104 2 18302063659313921517 78938 1 (by decide +kernel) (by decide +kernel))))
                  (join
                    (masked 3078576 3116683 70 190 185 15 104 3 281479271743489 38107 1 (by decide +kernel) cover32.1)
                    (join
                      (masked 3116683 3198701 70 190 185 24 105 4 17762186484829386367 82018 1 (by decide +kernel) cover32.2)
                      (masked 3198701 3237121 71 190 185 30 105 2 281479271743489 38420 1 (by decide +kernel) cover33.1)))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 3237121 3322308 71 190 185 18 106 4 18297560128404979197 85187 1 (by decide +kernel) cover33.2)
                    (masked 3322308 3361016 72 190 185 24 106 2 281479271743489 38708 1 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 3361016 3449464 73 190 185 18 107 4 18338647237275416319 88448 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 3449464 3488434 74 190 185 15 107 2 281479271743489 38970 1 (by decide +kernel) cover36.1)
                      (masked 3488434 3580235 74 190 185 24 108 2 18297560059685502445 91801 1 (by decide +kernel) cover36.2))))
                (join
                  (join
                    (masked 3580235 3619441 75 190 185 15 108 3 281479271743489 39206 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 3619441 3714689 76 190 185 18 109 4 18374676584041805439 95248 1 (by decide +kernel) (by decide +kernel))
                      (masked 3714689 3754103 77 190 185 24 109 4 281479271743489 39414 1 (by decide +kernel) cover39.1)))
                  (join
                    (masked 3754103 3852895 77 190 185 24 110 2 18297560128404979197 98792 1 (by decide +kernel) cover39.2)
                    (join
                      (masked 3852895 3892489 78 190 185 15 110 2 281479271743489 39594 1 (by decide +kernel) cover40.1)
                      (masked 3892489 3994923 78 190 185 30 111 2 17762186484829386367 102434 1 (by decide +kernel) cover40.2)))))
              (join
                (join
                  (join
                    (masked 3994923 4034666 79 190 185 15 111 3 281479271743489 39743 1 (by decide +kernel) (by decide +kernel))
                    (masked 4034666 4140841 80 190 185 18 112 4 18302063659313921517 106175 1 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 4140841 4180702 81 190 185 30 112 2 281479271743489 39861 1 (by decide +kernel) cover43.1)
                    (join
                      (masked 4180702 4290721 81 190 185 30 113 2 17798224077941374719 110019 1 (by decide +kernel) cover43.2)
                      (masked 4290721 4330668 82 190 185 15 113 2 281479271743489 39947 1 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 4330668 4444633 83 190 185 30 114 2 18297560059685502445 113965 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 4444633 4484632 84 190 185 15 114 3 281479271743489 39999 1 (by decide +kernel) cover46.1)
                      (masked 4484632 4602649 84 190 185 18 115 4 18374676584041805439 118017 1 (by decide +kernel) cover46.2)))
                  (join
                    (masked 4602649 4642666 85 190 185 18 115 4 281479271743489 40017 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 4642666 4764841 86 190 185 18 116 2 18302063659313921517 122175 1 (by decide +kernel) (by decide +kernel))
                      (masked 4764841 4971226 87 190 185 24 116 3 281479271743489 103193 2 (by decide +kernel) (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 4971226 5102047 89 190 185 18 118 4 18297560128404979197 130821 1 (by decide +kernel) (by decide +kernel))
                    (masked 5102047 5141896 90 190 185 18 118 4 281479271743489 39849 1 (by decide +kernel) cover51.1))
                  (join
                    (masked 5141896 5277209 90 190 185 18 119 4 17762195830686613119 135313 1 (by decide +kernel) cover51.2)
                    (join
                      (masked 5277209 5316924 91 190 185 24 119 2 281479271743489 39715 1 (by decide +kernel) (by decide +kernel))
                      (masked 5316924 5456843 92 190 185 24 120 2 18297560059685502445 139919 1 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 5456843 5496382 93 190 185 15 120 3 281479271743489 39539 1 (by decide +kernel) cover54.1)
                    (join
                      (masked 5496382 5641024 93 190 185 18 121 4 17762195830686613119 144642 1 (by decide +kernel) cover54.2)
                      (masked 5641024 5680346 95 190 185 18 121 4 281479271743489 39322 1 (by decide +kernel) cover55.1)))
                  (join
                    (masked 5680346 5829828 95 190 185 12 122 2 18297560128404979197 74741 2 (by decide +kernel) cover55.2)
                    (join
                      (masked 5829828 5868889 96 190 185 15 122 2 281479271743489 39061 1 (by decide +kernel) cover56.1)
                      (masked 5868889 6023333 96 190 185 18 123 4 17762186484829386367 77222 2 (by decide +kernel) cover56.2)))))
              (join
                (join
                  (join
                    (masked 6023333 6062087 98 190 185 15 123 3 281479271743489 38754 1 (by decide +kernel) cover57.1)
                    (masked 6062087 6221616 98 190 185 18 124 4 18302063659313921517 79765 2 (by decide +kernel) cover57.2))
                  (join
                    (masked 6221616 6260017 99 190 185 18 124 4 281479271743489 38401 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 6260017 6424754 100 190 185 24 125 2 18374676584041805439 82369 2 (by decide +kernel) (by decide +kernel))
                      (masked 6424754 6462754 101 190 185 15 125 2 281479271743489 38000 1 (by decide +kernel) cover60.1))))
                (join
                  (join
                    (masked 6462754 6632826 101 190 185 15 126 2 18297560059685502445 85036 2 (by decide +kernel) cover60.2)
                    (join
                      (masked 6632826 6670376 103 190 185 15 126 3 281479271743489 37550 1 (by decide +kernel) cover61.1)
                      (masked 6670376 6845912 103 190 185 18 127 4 17798224077941374719 87768 2 (by decide +kernel) cover61.2)))
                  (join
                    (masked 6845912 6882961 104 190 185 18 127 4 281479271743489 37049 1 (by decide +kernel) cover62.1)
                    (join
                      (masked 6882961 7064091 104 190 185 15 128 2 18302063659313921517 90565 2 (by decide +kernel) cover62.2)
                      (masked 7064091 7100587 106 190 185 15 128 2 281479271743489 36496 1 (by decide +kernel) cover63.1))))))))
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 7100587 7287445 106 190 185 24 129 2 17762186484829386367 93429 2 (by decide +kernel) cover63.2)
                    (masked 7287445 7323334 107 190 185 15 129 3 281479271743489 35889 1 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 7323334 7516053 108 190 185 30 130 2 18297560128404979197 96360 2 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 7516053 7551281 109 190 185 24 130 2 281479271743489 35228 1 (by decide +kernel) cover66.1)
                      (masked 7551281 7749998 109 190 185 18 131 4 18374676584041805439 99359 2 (by decide +kernel) cover66.2))))
                (join
                  (join
                    (masked 7749998 7784508 111 190 185 30 131 2 281479271743489 34510 1 (by decide +kernel) cover67.1)
                    (join
                      (masked 7784508 7989363 111 190 185 15 132 2 18297560059685502445 102428 2 (by decide +kernel) cover67.2)
                      (masked 7989363 8023096 113 190 185 15 132 3 281479271743489 33733 1 (by decide +kernel) cover68.1)))
                  (join
                    (masked 8023096 8234230 113 190 185 24 133 4 18338647237275416319 105567 2 (by decide +kernel) cover68.2)
                    (join
                      (masked 8234230 8267127 114 190 185 18 133 4 281479271743489 32897 1 (by decide +kernel) (by decide +kernel))
                      (masked 8267127 8484683 115 190 185 15 134 3 18297560128404979197 108778 2 (by decide +kernel) (by decide +kernel))))))
              (join
                (join
                  (join
                    (masked 8484683 8516683 116 190 185 15 134 2 281479271743489 32000 1 (by decide +kernel) cover71.1)
                    (masked 8516683 8740806 116 190 185 24 135 2 17762186484829386367 112062 2 (by decide +kernel) cover71.2))
                  (join
                    (masked 8740806 8771847 118 190 185 15 135 3 281479271743489 31041 1 (by decide +kernel) cover72.1)
                    (join
                      (masked 8771847 9002685 118 190 185 18 136 4 18302063659313921517 115419 2 (by decide +kernel) cover72.2)
                      (masked 9002685 9032702 120 190 185 18 136 4 281479271743489 30017 1 (by decide +kernel) cover73.1))))
                (join
                  (join
                    (masked 9032702 9270405 120 190 185 24 137 2 17762195830686613119 118852 2 (by decide +kernel) cover73.2)
                    (join
                      (masked 9270405 9299332 121 190 185 12 137 2 281479271743489 28927 1 (by decide +kernel) cover74.1)
                      (masked 9299332 9544051 121 190 185 15 138 2 18297560059685502445 122360 2 (by decide +kernel) cover74.2)))
                  (join
                    (masked 9544051 9571822 123 190 185 15 138 3 281479271743489 27771 1 (by decide +kernel) cover75.1)
                    (join
                      (masked 9571822 9823712 123 190 185 18 139 4 18338647237275416319 125945 2 (by decide +kernel) cover75.2)
                      (masked 9823712 9850257 125 190 185 18 139 4 281479271743489 26545 1 (by decide +kernel) cover76.1))))))
            (join
              (join
                (join
                  (join
                    (masked 9850257 10109474 125 190 185 15 140 3 18302063659313921517 129609 2 (by decide +kernel) cover76.2)
                    (masked 10109474 10134723 127 190 185 15 140 2 281479271743489 25249 1 (by decide +kernel) cover77.1))
                  (join
                    (masked 10134723 10401426 127 190 185 30 141 2 17762186484829386367 133352 2 (by decide +kernel) cover77.2)
                    (join
                      (masked 10401426 10425306 129 190 185 15 141 3 281479271743489 23880 1 (by decide +kernel) cover78.1)
                      (masked 10425306 10699656 129 190 185 18 142 4 18297560128404979197 137175 2 (by decide +kernel) cover78.2))))
                (join
                  (join
                    (masked 10699656 10722093 130 190 185 30 142 2 281479271743489 22437 1 (by decide +kernel) cover79.1)
                    (join
                      (masked 10722093 11004253 130 190 185 30 143 2 17798224077941374719 141080 2 (by decide +kernel) cover79.2)
                      (masked 11004253 11025172 132 190 185 15 143 2 281479271743489 20919 1 (by decide +kernel) cover80.1)))
                  (join
                    (masked 11025172 11315308 132 190 185 30 144 2 18297560059685502445 145068 2 (by decide +kernel) cover80.2)
                    (join
                      (masked 11315308 11334632 134 190 185 15 144 3 281479271743489 19324 1 (by decide +kernel) cover81.1)
                      (masked 11334632 11632912 134 190 185 18 145 4 17798224077941374719 99427 3 (by decide +kernel) cover81.2)))))
              (join
                (join
                  (join
                    (masked 11632912 11650561 136 190 185 30 145 2 281479271743489 17649 1 (by decide +kernel) cover82.1)
                    (masked 11650561 11957155 136 190 185 12 146 2 18297560128404979197 102198 3 (by decide +kernel) cover82.2))
                  (join
                    (masked 11957155 11973049 138 190 185 12 146 2 281479271743489 15894 1 (by decide +kernel) cover83.1)
                    (join
                      (masked 11973049 12288129 138 190 185 18 147 2 17762186484829386367 105027 3 (by decide +kernel) cover83.2)
                      (masked 12288129 12302186 140 190 185 15 147 3 281479271743489 14057 1 (by decide +kernel) cover84.1))))
                (join
                  (join
                    (masked 12302186 12625927 140 190 185 18 148 4 18302063659313921517 107914 3 (by decide +kernel) cover84.2)
                    (join
                      (masked 12625927 12638062 142 190 185 18 148 4 281479271743489 12135 1 (by decide +kernel) cover85.1)
                      (masked 12638062 12970643 142 190 185 18 149 2 18338647237275416319 110861 3 (by decide +kernel) cover85.2)))
                  (join
                    (masked 12970643 12980770 144 190 185 12 149 2 281479271743489 10127 1 (by decide +kernel) cover86.1)
                    (join
                      (masked 12980770 13322369 144 190 185 15 150 2 18297560059685502445 113867 3 (by decide +kernel) cover86.2)
                      (masked 13322369 13330401 145 190 185 15 150 3 281479271743489 8032 1 (by decide +kernel) (by decide +kernel))))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 13330401 13681201 146 190 185 18 151 4 17762195830686613119 116934 3 (by decide +kernel) (by decide +kernel))
                    (masked 13681201 13687047 147 190 185 24 151 2 281479271743489 5846 1 (by decide +kernel) cover89.1))
                  (join
                    (masked 13687047 14047233 147 190 185 18 152 2 18302063659313921517 120062 3 (by decide +kernel) cover89.2)
                    (join
                      (masked 14047233 14050803 149 190 185 12 152 2 281479271743489 3570 1 (by decide +kernel) cover90.1)
                      (masked 14050803 14420561 149 190 185 18 153 2 17762186484829386367 123253 3 (by decide +kernel) cover90.2))))
                (join
                  (join
                    (masked 14420561 14421761 151 190 185 15 153 3 281479271743489 1200 1 (by decide +kernel) cover91.1)
                    (join
                      (masked 14421761 14800017 151 190 185 18 154 4 18297560128404979197 126086 3 (by decide +kernel) cover91.2)
                      (direct 14800017 14801281 155 (by decide +kernel))))
                  (join
                    (masked 14801281 15189491 153 190 185 18 155 2 18338647237275416319 129404 3 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 15189491 15578801 155 190 185 15 156 3 281479271743489 129770 3 (by decide +kernel) (by decide +kernel))
                      (masked 15578801 15979521 157 190 185 18 157 4 18374676584041805439 133574 3 (by decide +kernel) (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 15979521 15988769 158 (by decide +kernel))
                    (masked 15988769 16387923 159 190 185 12 158 2 18297560128404979197 133052 3 (by decide +kernel) (by decide +kernel)))
                  (join
                    (direct 16387923 16400035 159 (by decide +kernel))
                    (join
                      (masked 16400035 16804103 161 190 185 24 159 2 17762186484829386367 134690 3 (by decide +kernel) (by decide +kernel))
                      (direct 16804103 16819184 160 (by decide +kernel)))))
                (join
                  (join
                    (masked 16819184 17228161 164 190 185 18 160 4 18302063659313921517 136326 3 (by decide +kernel) (by decide +kernel))
                    (join
                      (direct 17228161 17246316 161 (by decide +kernel))
                      (masked 17246316 17660194 166 190 185 24 161 2 17798224077941374719 137960 3 (by decide +kernel) (by decide +kernel))))
                  (join
                    (direct 17660194 17681533 162 (by decide +kernel))
                    (join
                      (masked 17681533 18100302 168 190 185 15 162 2 18297560059685502445 139590 3 (by decide +kernel) (by decide +kernel))
                      (direct 18100302 18124936 163 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 18124936 18548586 170 190 185 18 163 4 18374676584041805439 141217 3 (by decide +kernel) (by decide +kernel))
                    (direct 18548586 18576626 164 (by decide +kernel)))
                  (join
                    (masked 18576626 19005145 172 190 185 15 164 2 18302063659313921517 142840 3 (by decide +kernel) (by decide +kernel))
                    (join
                      (direct 19005145 19036706 165 (by decide +kernel))
                      (masked 19036706 19470081 174 190 185 24 165 2 17762186484829386367 144459 3 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (direct 19470081 19505280 166 (by decide +kernel))
                    (join
                      (masked 19505280 19943496 175 190 185 18 166 4 18297560128404979197 109554 4 (by decide +kernel) cover103.1)
                      (direct 19943496 19982451 167 (by decide +kernel))))
                  (join
                    (masked 19982451 20425492 175 190 185 15 167 2 17762195830686613119 110761 4 (by decide +kernel) cover103.2.1)
                    (join
                      (direct 20425492 20468325 168 (by decide +kernel))
                      (masked 20468325 20916173 175 190 185 15 168 3 18297560059685502445 111962 4 (by decide +kernel) cover103.2.2.1)))))
              (join
                (join
                  (join
                    (direct 20916173 20963005 169 (by decide +kernel))
                    (masked 20963005 21415642 175 190 185 18 169 4 17762195830686613119 113160 4 (by decide +kernel) cover103.2.2.2.1))
                  (join
                    (direct 21415642 21466598 170 (by decide +kernel))
                    (join
                      (masked 21466598 21924003 175 190 185 30 170 2 18297560128404979197 114352 4 (by decide +kernel) cover103.2.2.2.2.1)
                      (direct 21924003 21979211 171 (by decide +kernel)))))
                (join
                  (join
                    (masked 21979211 22441361 175 190 185 18 171 2 17762186484829386367 115538 4 (by decide +kernel) cover103.2.2.2.2.2.1)
                    (join
                      (direct 22441361 22500950 172 (by decide +kernel))
                      (masked 22500950 22967822 175 190 185 18 172 4 18302063659313921517 116718 4 (by decide +kernel) cover103.2.2.2.2.2.2.1)))
                  (join
                    (direct 22967822 23031923 173 (by decide +kernel))
                    (join
                      (masked 23031923 23503492 175 190 185 24 173 2 18374676584041805439 117893 4 (by decide +kernel) cover103.2.2.2.2.2.2.2.1)
                      (direct 23503492 23572238 174 (by decide +kernel))))))))))
      (join
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 23572238 24048478 175 190 185 12 174 2 18297560059685502445 119060 4 (by decide +kernel) cover103.2.2.2.2.2.2.2.2.1)
                    (direct 24048478 24122005 175 (by decide +kernel)))
                  (join
                    (masked 24122005 24602887 175 190 185 18 175 4 17798224077941374719 120221 4 (by decide +kernel) cover103.2.2.2.2.2.2.2.2.2)
                    (join
                      (direct 24602887 24681333 176 (by decide +kernel))
                      (masked 24681333 25166827 175 190 185 15 176 2 18302063659313921517 121374 4 (by decide +kernel) cover104.1))))
                (join
                  (join
                    (direct 25166827 25250331 177 (by decide +kernel))
                    (join
                      (masked 25250331 25740407 175 190 185 24 177 2 17762186484829386367 122519 4 (by decide +kernel) cover104.2.1)
                      (direct 25740407 25829112 178 (by decide +kernel))))
                  (join
                    (masked 25829112 26323736 175 190 185 18 178 4 18297560128404979197 123656 4 (by decide +kernel) cover104.2.2.1)
                    (join
                      (direct 26323736 26417786 179 (by decide +kernel))
                      (masked 26417786 26916924 175 190 185 18 179 2 18374676584041805439 124785 4 (by decide +kernel) cover104.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 26916924 27016466 180 (by decide +kernel))
                    (masked 27016466 27520081 175 190 185 12 180 2 18297560059685502445 125904 4 (by decide +kernel) cover104.2.2.2.2.1))
                  (join
                    (direct 27520081 27625264 181 (by decide +kernel))
                    (join
                      (masked 27625264 28133318 175 190 185 18 181 4 18338647237275416319 127014 4 (by decide +kernel) cover104.2.2.2.2.2.1)
                      (direct 28133318 28244293 182 (by decide +kernel)))))
                (join
                  (join
                    (masked 28244293 28756747 175 190 185 15 182 2 18297560128404979197 128114 4 (by decide +kernel) cover104.2.2.2.2.2.2.1)
                    (join
                      (direct 28756747 28873668 183 (by decide +kernel))
                      (masked 28873668 29390481 175 190 185 37 183 2 17762186484829386367 129204 4 (by decide +kernel) cover104.2.2.2.2.2.2.2.1)))
                  (join
                    (direct 29390481 29513504 184 (by decide +kernel))
                    (join
                      (masked 29513504 30034632 175 190 185 18 184 4 18302063659313921517 130282 4 (by decide +kernel) cover104.2.2.2.2.2.2.2.2.1)
                      (direct 30034632 30163915 185 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 30163915 30689314 175 190 185 18 185 2 17762195830686613119 131350 4 (by decide +kernel) cover104.2.2.2.2.2.2.2.2.2)
                    (direct 30689314 30825017 186 (by decide +kernel)))
                  (join
                    (masked 30825017 31354641 175 190 185 15 186 3 18297560059685502445 132406 4 (by decide +kernel) cover105.1)
                    (join
                      (direct 31354641 31496927 187 (by decide +kernel))
                      (masked 31496927 32030727 175 190 185 18 187 4 18338647237275416319 133450 4 (by decide +kernel) cover105.2.1))))
                (join
                  (join
                    (direct 32030727 32179763 188 (by decide +kernel))
                    (join
                      (masked 32179763 32717689 175 190 185 15 188 2 18302063659313921517 134482 4 (by decide +kernel) cover105.2.2.1)
                      (direct 32717689 32873641 189 (by decide +kernel))))
                  (join
                    (masked 32873641 33415642 175 190 185 18 189 2 17762186484829386367 135501 4 (by decide +kernel) cover105.2.2.2.1)
                    (join
                      (direct 33415642 33578681 190 (by decide +kernel))
                      (masked 33578681 34124702 175 190 185 18 190 4 18297560128404979197 136506 4 (by decide +kernel) cover105.2.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 34124702 34295001 191 (by decide +kernel))
                    (masked 34295001 34844988 175 190 185 24 191 2 17798224077941374719 137497 4 (by decide +kernel) cover105.2.2.2.2.2.1))
                  (join
                    (direct 34844988 35022721 192 (by decide +kernel))
                    (join
                      (masked 35022721 35576616 175 190 185 15 192 3 18297560059685502445 138474 4 (by decide +kernel) cover105.2.2.2.2.2.2.1)
                      (direct 35576616 35761961 193 (by decide +kernel)))))
                (join
                  (join
                    (masked 35761961 36319706 175 190 185 18 193 4 17798224077941374719 139437 4 (by decide +kernel) cover105.2.2.2.2.2.2.2.1)
                    (join
                      (direct 36319706 36512843 194 (by decide +kernel))
                      (masked 36512843 37275487 175 190 185 15 194 2 18297560128404979197 127108 6 (by decide +kernel) cover105.2.2.2.2.2.2.2.2.1)))
                  (join
                    (masked 37275487 37840746 175 190 185 30 195 3 281479271743489 141315 4 (by decide +kernel) cover105.2.2.2.2.2.2.2.2.2)
                    (join
                      (masked 37840746 38618936 175 190 185 18 196 4 18302063659313921517 129699 6 (by decide +kernel) cover106.1)
                      (direct 38618936 38836555 197 (by decide +kernel))))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 38836555 39409068 175 190 185 18 197 2 18338647237275416319 143129 4 (by decide +kernel) cover106.2.1)
                    (direct 39409068 39635224 198 (by decide +kernel)))
                  (join
                    (masked 39635224 40211262 175 190 185 15 198 2 18297560059685502445 144010 4 (by decide +kernel) cover106.2.2.1)
                    (join
                      (direct 40211262 40446148 199 (by decide +kernel))
                      (masked 40446148 41025642 175 190 185 18 199 4 17762195830686613119 144874 4 (by decide +kernel) cover106.2.2.2.1))))
                (join
                  (join
                    (direct 41025642 41269453 200 (by decide +kernel))
                    (join
                      (masked 41269453 41852329 175 190 185 12 200 2 18302063659313921517 145719 4 (by decide +kernel) cover106.2.2.2.2.1)
                      (direct 41852329 42105264 201 (by decide +kernel))))
                  (join
                    (masked 42105264 42691447 175 190 185 18 201 2 17762186484829386367 117237 5 (by decide +kernel) cover106.2.2.2.2.2.1)
                    (join
                      (direct 42691447 42953706 202 (by decide +kernel))
                      (masked 42953706 43543121 175 190 185 18 202 4 18297560128404979197 117883 5 (by decide +kernel) cover106.2.2.2.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 43543121 43814906 203 (by decide +kernel))
                    (masked 43814906 44407474 175 190 185 18 203 2 18338647237275416319 118514 5 (by decide +kernel) cover106.2.2.2.2.2.2.2.1))
                  (join
                    (direct 44407474 44688992 204 (by decide +kernel))
                    (join
                      (masked 44688992 45284632 175 190 185 18 204 2 18297560059685502445 119128 5 (by decide +kernel) cover106.2.2.2.2.2.2.2.2.1)
                      (direct 45284632 45576091 205 (by decide +kernel)))))
                (join
                  (join
                    (masked 45576091 46174721 175 190 185 18 205 4 18374676584041805439 119726 5 (by decide +kernel) cover106.2.2.2.2.2.2.2.2.2)
                    (join
                      (direct 46174721 46476333 206 (by decide +kernel))
                      (masked 46476333 47077867 175 190 185 15 206 2 18297560128404979197 120307 5 (by decide +kernel) cover107.1)))
                  (join
                    (direct 47077867 47389845 207 (by decide +kernel))
                    (join
                      (masked 47389845 47994198 175 190 185 24 207 2 17762186484829386367 120871 5 (by decide +kernel) cover107.2.1)
                      (direct 47994198 48316758 208 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 48316758 48923841 175 190 185 18 208 4 18302063659313921517 121417 5 (by decide +kernel) cover107.2.2.1)
                    (direct 48923841 49257203 209 (by decide +kernel)))
                  (join
                    (masked 49257203 49866924 175 190 185 18 209 4 17798224077941374719 121945 5 (by decide +kernel) cover107.2.2.2.1)
                    (join
                      (direct 49866924 50211310 210 (by decide +kernel))
                      (masked 50211310 50823576 175 190 185 15 210 2 18297560059685502445 122454 5 (by decide +kernel) cover107.2.2.2.2.1))))
                (join
                  (join
                    (direct 50823576 51179211 211 (by decide +kernel))
                    (join
                      (masked 51179211 51793927 175 190 185 18 211 4 18374676584041805439 122944 5 (by decide +kernel) cover107.2.2.2.2.2.1)
                      (direct 51793927 52161038 212 (by decide +kernel))))
                  (join
                    (masked 52161038 52778107 175 190 185 15 212 2 18302063659313921517 123414 5 (by decide +kernel) cover107.2.2.2.2.2.2.1)
                    (join
                      (direct 52778107 53156925 213 (by decide +kernel))
                      (masked 53156925 53776247 175 190 185 24 213 2 17762186484829386367 123865 5 (by decide +kernel) cover107.2.2.2.2.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 53776247 54167005 214 (by decide +kernel))
                    (masked 54167005 54788478 175 190 185 18 214 4 18297560128404979197 124295 5 (by decide +kernel) cover107.2.2.2.2.2.2.2.2))
                  (join
                    (direct 54788478 55191411 215 (by decide +kernel))
                    (join
                      (masked 55191411 55814932 175 190 185 24 215 2 17762195830686613119 124705 5 (by decide +kernel) cover108.1)
                      (direct 55814932 56230280 216 (by decide +kernel)))))
                (join
                  (join
                    (masked 56230280 56855742 175 190 185 15 216 2 18297560059685502445 125093 5 (by decide +kernel) cover108.2.1)
                    (join
                      (direct 56855742 57283746 217 (by decide +kernel))
                      (masked 57283746 57911041 175 190 185 18 217 4 17762195830686613119 125459 5 (by decide +kernel) cover108.2.2.1)))
                  (join
                    (direct 57911041 58351946 218 (by decide +kernel))
                    (join
                      (masked 58351946 58980963 175 190 185 12 218 2 18297560128404979197 125804 5 (by decide +kernel) cover108.2.2.2.1)
                      (direct 58980963 59435016 219 (by decide +kernel)))))))))
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 59435016 60065642 175 190 185 30 219 2 17762186484829386367 126126 5 (by decide +kernel) cover108.2.2.2.2.1)
                    (direct 60065642 60533093 220 (by decide +kernel)))
                  (join
                    (masked 60533093 61165213 175 190 185 18 220 4 18302063659313921517 126424 5 (by decide +kernel) cover108.2.2.2.2.2.1)
                    (join
                      (direct 61165213 61646316 221 (by decide +kernel))
                      (masked 61646316 62279812 175 190 185 24 221 2 18374676584041805439 126700 5 (by decide +kernel) cover108.2.2.2.2.2.2.1))))
                (join
                  (join
                    (direct 62279812 62774824 222 (by decide +kernel))
                    (join
                      (masked 62774824 63409576 175 190 185 30 222 2 18297560059685502445 126951 5 (by decide +kernel) cover108.2.2.2.2.2.2.2)
                      (direct 63409576 63918755 223 (by decide +kernel))))
                  (join
                    (masked 63918755 64554641 175 190 185 18 223 4 17798224077941374719 127178 5 (by decide +kernel) cover109.1)
                    (join
                      (direct 64554641 65078249 224 (by decide +kernel))
                      (masked 65078249 65715145 175 190 185 12 224 2 18302063659313921517 127380 5 (by decide +kernel) cover109.2.1)))))
              (join
                (join
                  (join
                    (direct 65715145 66253447 225 (by decide +kernel))
                    (masked 66253447 66891226 175 190 185 24 225 2 17762186484829386367 127556 5 (by decide +kernel) cover109.2.2.1))
                  (join
                    (direct 66891226 67444491 226 (by decide +kernel))
                    (join
                      (masked 67444491 68083022 175 190 185 18 226 4 18297560128404979197 127707 5 (by decide +kernel) cover109.2.2.2.1)
                      (direct 68083022 68651521 227 (by decide +kernel)))))
                (join
                  (join
                    (masked 68651521 69290674 175 190 185 24 227 2 18374676584041805439 127831 5 (by decide +kernel) cover109.2.2.2.2.1)
                    (join
                      (direct 69290674 69874681 228 (by decide +kernel))
                      (masked 69874681 70514321 175 190 185 15 228 3 18297560059685502445 127928 5 (by decide +kernel) cover109.2.2.2.2.2.1)))
                  (join
                    (direct 70514321 71114113 229 (by decide +kernel))
                    (join
                      (masked 71114113 71754103 175 190 185 18 229 4 18338647237275416319 127998 5 (by decide +kernel) cover109.2.2.2.2.2.2.1)
                      (direct 71754103 72369961 230 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 72369961 73010163 175 190 185 15 230 2 18297560128404979197 128041 5 (by decide +kernel) cover109.2.2.2.2.2.2.2.1)
                    (direct 73010163 73642369 231 (by decide +kernel)))
                  (join
                    (masked 73642369 74282641 175 190 185 24 231 2 17762186484829386367 128055 5 (by decide +kernel) cover109.2.2.2.2.2.2.2.2)
                    (join
                      (direct 74282641 74931483 232 (by decide +kernel))
                      (masked 74931483 75571681 175 190 185 18 232 4 18302063659313921517 128040 5 (by decide +kernel) cover110.1))))
                (join
                  (join
                    (direct 75571681 76237447 233 (by decide +kernel))
                    (join
                      (masked 76237447 77560409 175 190 185 24 233 2 17762195830686613119 132297 10 (by decide +kernel) cover110.2.1)
                      (masked 77560409 78200017 175 190 185 15 234 3 281479271743489 127922 5 (by decide +kernel) cover110.2.2.1)))
                  (join
                    (masked 78200017 79539601 175 190 185 24 235 4 18338647237275416319 133959 10 (by decide +kernel) cover110.2.2.2.1)
                    (join
                      (direct 79539601 80257912 236 (by decide +kernel))
                      (masked 80257912 80896323 175 190 185 15 236 2 18302063659313921517 127683 5 (by decide +kernel) cover110.2.2.2.2)))))
              (join
                (join
                  (join
                    (direct 80896323 81632748 237 (by decide +kernel))
                    (masked 81632748 82270327 175 190 185 24 237 2 17762186484829386367 127516 5 (by decide +kernel) cover111.1))
                  (join
                    (direct 82270327 83025173 238 (by decide +kernel))
                    (join
                      (masked 83025173 83661761 175 190 185 18 238 4 18297560128404979197 127318 5 (by decide +kernel) cover111.2.1)
                      (direct 83661761 84435336 239 (by decide +kernel)))))
                (join
                  (join
                    (masked 84435336 85070770 175 190 185 24 239 2 17798224077941374719 127087 5 (by decide +kernel) cover111.2.2.1)
                    (join
                      (direct 85070770 85863386 240 (by decide +kernel))
                      (masked 85863386 86497502 175 190 185 15 240 2 18297560059685502445 126824 5 (by decide +kernel) cover111.2.2.2.1)))
                  (join
                    (direct 86497502 87309474 241 (by decide +kernel))
                    (join
                      (masked 87309474 87942106 175 190 185 18 241 4 17798224077941374719 126527 5 (by decide +kernel) cover111.2.2.2.2.1)
                      (direct 87942106 88773752 242 (by decide +kernel))))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 88773752 89404729 175 190 185 15 242 2 18297560128404979197 126196 5 (by decide +kernel) cover111.2.2.2.2.2.1)
                    (direct 89404729 90256371 243 (by decide +kernel)))
                  (join
                    (masked 90256371 90885521 175 190 185 30 243 2 17762186484829386367 125830 5 (by decide +kernel) cover111.2.2.2.2.2.2.1)
                    (join
                      (direct 90885521 91757485 244 (by decide +kernel))
                      (masked 91757485 92384632 175 190 185 18 244 4 18302063659313921517 125430 5 (by decide +kernel) cover111.2.2.2.2.2.2.2.1))))
                (join
                  (join
                    (direct 92384632 93277245 245 (by decide +kernel))
                    (join
                      (masked 93277245 93902212 175 190 185 18 245 2 18338647237275416319 124994 5 (by decide +kernel) cover111.2.2.2.2.2.2.2.2)
                      (direct 93902212 94815806 246 (by decide +kernel))))
                  (join
                    (masked 94815806 95438413 175 190 185 15 246 2 18297560059685502445 124522 5 (by decide +kernel) cover112.1)
                    (join
                      (direct 95438413 96373323 247 (by decide +kernel))
                      (masked 96373323 96993386 175 190 185 18 247 4 17762195830686613119 124013 5 (by decide +kernel) cover112.2.1)))))
              (join
                (join
                  (join
                    (direct 96993386 97949950 248 (by decide +kernel))
                    (masked 97949950 98567283 175 190 185 24 248 2 18302063659313921517 123467 5 (by decide +kernel) cover112.2.2.1))
                  (join
                    (direct 98567283 99545843 249 (by decide +kernel))
                    (join
                      (masked 99545843 100160257 175 190 185 18 249 2 17762186484829386367 122883 5 (by decide +kernel) cover112.2.2.2.1)
                      (direct 100160257 101161158 250 (by decide +kernel)))))
                (join
                  (join
                    (masked 101161158 101772462 175 190 185 18 250 4 18297560128404979197 122261 5 (by decide +kernel) cover112.2.2.2.2.1)
                    (join
                      (direct 101772462 102796053 251 (by decide +kernel))
                      (masked 102796053 103404052 175 190 185 15 251 2 18338647237275416319 121600 5 (by decide +kernel) cover112.2.2.2.2.2.1)))
                  (join
                    (direct 103404052 104450685 252 (by decide +kernel))
                    (join
                      (masked 104450685 105055182 175 190 185 15 252 2 18297560059685502445 120900 5 (by decide +kernel) cover112.2.2.2.2.2.2.1)
                      (direct 105055182 106125211 253 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 106125211 106726007 175 190 185 18 253 4 18374676584041805439 120160 5 (by decide +kernel) cover112.2.2.2.2.2.2.2.1)
                    (direct 106726007 107819792 254 (by decide +kernel)))
                  (join
                    (masked 107819792 108416683 175 190 185 12 254 2 18297560128404979197 119379 5 (by decide +kernel) cover112.2.2.2.2.2.2.2.2.1)
                    (join
                      (direct 108416683 109534586 255 (by decide +kernel))
                      (masked 109534586 110127367 175 190 185 24 255 2 17762186484829386367 118557 5 (by decide +kernel) cover112.2.2.2.2.2.2.2.2.2))))
                (join
                  (join
                    (direct 110127367 111269754 256 (by decide +kernel))
                    (join
                      (masked 111269754 111858216 175 190 185 18 256 4 18302063659313921517 117693 5 (by decide +kernel) cover113.1)
                      (direct 111858216 113025456 257 (by decide +kernel))))
                  (join
                    (masked 113025456 113609388 175 190 185 24 257 2 17798224077941374719 145983 4 (by decide +kernel) cover113.2.1)
                    (join
                      (direct 113609388 114801853 258 (by decide +kernel))
                      (masked 114801853 115381041 175 190 185 15 258 2 18297560059685502445 144797 4 (by decide +kernel) cover113.2.2.1)))))
              (join
                (join
                  (join
                    (direct 115381041 116599108 259 (by decide +kernel))
                    (masked 116599108 117173334 175 190 185 18 259 4 18374676584041805439 143557 4 (by decide +kernel) cover113.2.2.2.1))
                  (join
                    (direct 117173334 118417384 260 (by decide +kernel))
                    (join
                      (masked 118417384 118986427 175 190 185 15 260 3 18302063659313921517 142261 4 (by decide +kernel) cover113.2.2.2.2.1)
                      (direct 118986427 120256843 261 (by decide +kernel)))))
                (join
                  (join
                    (masked 120256843 120820481 175 190 185 24 261 4 17762186484829386367 140910 4 (by decide +kernel) cover113.2.2.2.2.2.1)
                    (join
                      (direct 120820481 122117649 262 (by decide +kernel))
                      (masked 122117649 122675656 175 190 185 18 262 4 18297560128404979197 139502 4 (by decide +kernel) cover113.2.2.2.2.2.2.1)))
                  (join
                    (direct 122675656 123999967 263 (by decide +kernel))
                    (join
                      (masked 123999967 124552114 175 190 185 18 263 2 17762195830686613119 138037 4 (by decide +kernel) cover113.2.2.2.2.2.2.2.1)
                      (direct 124552114 125903963 264 (by decide +kernel)))))))))))
    (join
      (join
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 125903963 126450017 175 190 185 15 264 3 18297560059685502445 136514 4 (by decide +kernel) cover113.2.2.2.2.2.2.2.2)
                    (direct 126450017 127829801 265 (by decide +kernel)))
                  (join
                    (masked 127829801 128369527 175 190 185 18 265 4 17762195830686613119 134932 4 (by decide +kernel) cover114.1)
                    (join
                      (direct 128369527 129777649 266 (by decide +kernel))
                      (masked 129777649 130310809 175 190 185 15 266 2 18297560128404979197 133290 4 (by decide +kernel) cover114.2.1))))
                (join
                  (join
                    (direct 130310809 131747673 267 (by decide +kernel))
                    (join
                      (masked 131747673 132274026 175 190 185 30 267 2 17762186484829386367 131589 4 (by decide +kernel) cover114.2.2.1)
                      (direct 132274026 133740041 268 (by decide +kernel))))
                  (join
                    (masked 133740041 134259342 175 190 185 18 268 4 18302063659313921517 129826 4 (by decide +kernel) cover114.2.2.2.1)
                    (join
                      (direct 134259342 135754921 269 (by decide +kernel))
                      (masked 135754921 136266924 175 190 185 24 269 2 18374676584041805439 128001 4 (by decide +kernel) cover114.2.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 136266924 137792483 270 (by decide +kernel))
                    (masked 137792483 138296936 175 190 185 15 270 2 18297560059685502445 126114 4 (by decide +kernel) cover114.2.2.2.2.2.1))
                  (join
                    (direct 138296936 139852895 271 (by decide +kernel))
                    (join
                      (masked 139852895 140349546 175 190 185 18 271 4 17798224077941374719 124163 4 (by decide +kernel) cover114.2.2.2.2.2.2.1)
                      (direct 140349546 141936329 272 (by decide +kernel)))))
                (join
                  (join
                    (masked 141936329 144042955 175 190 185 15 272 2 18302063659313921517 140442 15 (by decide +kernel) cover114.2.2.2.2.2.2.2.1)
                    (join
                      (masked 144042955 144523226 175 190 185 18 273 4 281479271743489 120068 4 (by decide +kernel) cover114.2.2.2.2.2.2.2.2)
                      (masked 144523226 146644632 175 190 185 18 274 4 18297560128404979197 141428 15 (by decide +kernel) cover115.1)))
                  (join
                    (direct 146644632 148326468 275 (by decide +kernel))
                    (join
                      (masked 148326468 148789308 175 190 185 18 275 2 18374676584041805439 115710 4 (by decide +kernel) cover115.2.1)
                      (direct 148789308 150503701 276 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 150503701 150957422 175 190 185 15 276 2 18297560059685502445 113431 4 (by decide +kernel) cover115.2.2.1)
                    (direct 150957422 152704816 277 (by decide +kernel)))
                  (join
                    (masked 152704816 153149146 175 190 185 18 277 4 18338647237275416319 111083 4 (by decide +kernel) cover115.2.2.2.1)
                    (join
                      (direct 153149146 154929986 278 (by decide +kernel))
                      (masked 154929986 155364649 175 190 185 15 278 2 18297560128404979197 144888 3 (by decide +kernel) cover115.2.2.2.2.1))))
                (join
                  (join
                    (direct 155364649 157179386 279 (by decide +kernel))
                    (join
                      (masked 157179386 157604103 175 190 185 18 279 2 17762186484829386367 141573 3 (by decide +kernel) cover115.2.2.2.2.2.1)
                      (direct 157604103 159453192 280 (by decide +kernel))))
                  (join
                    (masked 159453192 159867681 175 190 185 18 280 4 18302063659313921517 138163 3 (by decide +kernel) cover115.2.2.2.2.2.2.1)
                    (join
                      (direct 159867681 161751579 281 (by decide +kernel))
                      (masked 161751579 162155554 175 190 185 24 281 2 17762195830686613119 134659 3 (by decide +kernel) cover115.2.2.2.2.2.2.2.1)))))
              (join
                (join
                  (join
                    (direct 162155554 164074725 282 (by decide +kernel))
                    (masked 164074725 164467896 175 190 185 15 282 2 18297560059685502445 131057 3 (by decide +kernel) cover115.2.2.2.2.2.2.2.2))
                  (join
                    (direct 164467896 166422805 283 (by decide +kernel))
                    (join
                      (masked 166422805 166804881 175 190 185 18 283 4 18338647237275416319 127359 3 (by decide +kernel) cover116.1)
                      (direct 166804881 168795998 284 (by decide +kernel)))))
                (join
                  (join
                    (masked 168795998 169166683 175 190 185 15 284 2 18302063659313921517 123562 3 (by decide +kernel) cover116.2.1)
                    (join
                      (direct 169166683 171194483 285 (by decide +kernel))
                      (masked 171194483 171553478 175 190 185 18 285 2 17762186484829386367 119665 3 (by decide +kernel) cover116.2.2.1)))
                  (join
                    (direct 171553478 173618438 286 (by decide +kernel))
                    (join
                      (masked 173618438 173965441 175 190 185 18 286 4 18297560128404979197 115668 3 (by decide +kernel) cover116.2.2.2.1)
                      (direct 173965441 176068043 287 (by decide +kernel))))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 176068043 176402748 175 190 185 18 287 4 17798224077941374719 111569 3 (by decide +kernel) cover116.2.2.2.2.1)
                    (direct 176402748 178543478 288 (by decide +kernel)))
                  (join
                    (masked 178543478 178865576 175 190 185 15 288 3 18297560059685502445 107366 3 (by decide +kernel) cover116.2.2.2.2.2.1)
                    (join
                      (direct 178865576 181044925 289 (by decide +kernel))
                      (masked 181044925 181354103 175 190 185 30 289 4 17798224077941374719 103060 3 (by decide +kernel) cover116.2.2.2.2.2.2.1))))
                (join
                  (join
                    (direct 181354103 183572565 290 (by decide +kernel))
                    (join
                      (masked 183572565 183868507 175 190 185 15 290 2 18297560128404979197 98648 3 (by decide +kernel) cover116.2.2.2.2.2.2.2.1)
                      (direct 183868507 186126579 291 (by decide +kernel))))
                  (join
                    (masked 186126579 186408967 175 190 185 18 291 2 17762186484829386367 141194 2 (by decide +kernel) cover116.2.2.2.2.2.2.2.2.1)
                    (join
                      (direct 186408967 188707152 292 (by decide +kernel))
                      (masked 188707152 188975662 175 190 185 18 292 4 18302063659313921517 134255 2 (by decide +kernel) cover116.2.2.2.2.2.2.2.2.2)))))
              (join
                (join
                  (join
                    (direct 188975662 191314466 293 (by decide +kernel))
                    (masked 191314466 191568772 175 190 185 18 293 2 18338647237275416319 127153 2 (by decide +kernel) cover117.1))
                  (join
                    (direct 191568772 193948706 294 (by decide +kernel))
                    (join
                      (masked 193948706 194188478 175 190 185 15 294 2 18297560059685502445 119886 2 (by decide +kernel) cover117.2.1)
                      (direct 194188478 196610056 295 (by decide +kernel)))))
                (join
                  (join
                    (masked 196610056 196834961 175 190 185 18 295 4 17762195830686613119 112453 2 (by decide +kernel) cover117.2.2.1)
                    (join
                      (direct 196834961 199298701 296 (by decide +kernel))
                      (masked 199298701 199508403 175 190 185 15 296 3 18302063659313921517 104851 2 (by decide +kernel) cover117.2.2.2.1)))
                  (join
                    (direct 199508403 202014828 297 (by decide +kernel))
                    (join
                      (masked 202014828 202208986 175 190 185 18 297 2 17762186484829386367 97079 2 (by decide +kernel) cover117.2.2.2.2.1)
                      (direct 202208986 204758624 298 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (masked 204758624 204936893 175 190 185 18 298 4 18297560128404979197 89135 2 (by decide +kernel) cover117.2.2.2.2.2.1)
                    (direct 204936893 207530275 299 (by decide +kernel)))
                  (join
                    (masked 207530275 207692308 175 190 185 18 299 2 18338647237275416319 81017 2 (by decide +kernel) cover117.2.2.2.2.2.2.1)
                    (join
                      (direct 207692308 210329969 300 (by decide +kernel))
                      (masked 210329969 210475416 175 190 185 30 300 2 18297560059685502445 145447 1 (by decide +kernel) cover117.2.2.2.2.2.2.2.1))))
                (join
                  (join
                    (direct 210475416 213157895 301 (by decide +kernel))
                    (join
                      (masked 213157895 213286401 175 190 185 18 301 4 18374676584041805439 128506 1 (by decide +kernel) cover117.2.2.2.2.2.2.2.2.1)
                      (direct 213286401 216014243 302 (by decide +kernel))))
                  (join
                    (masked 216014243 216125449 175 190 185 15 302 2 18297560128404979197 111206 1 (by decide +kernel) cover117.2.2.2.2.2.2.2.2.2)
                    (join
                      (direct 216125449 218899201 303 (by decide +kernel))
                      (masked 218899201 218992746 175 190 185 15 303 2 17762186484829386367 93545 1 (by decide +kernel) cover118.1)))))
              (join
                (join
                  (join
                    (direct 218992746 221812961 304 (by decide +kernel))
                    (masked 221812961 221888478 175 190 185 18 304 4 18302063659313921517 75517 1 (by decide +kernel) cover118.2.1))
                  (join
                    (direct 221888478 224755713 305 (by decide +kernel))
                    (join
                      (masked 224755713 224812834 175 190 185 18 305 2 17798224077941374719 57121 1 (by decide +kernel) cover118.2.2.1)
                      (direct 224812834 227727649 306 (by decide +kernel)))))
                (join
                  (join
                    (masked 227727649 227766001 175 190 185 12 306 2 18297560059685502445 38352 1 (by decide +kernel) cover118.2.2.2)
                    (join
                      (direct 227766001 230728961 307 (by decide +kernel))
                      (masked 230728961 230748167 200 212 210 30 307 2 18374676584041805439 19206 1 (by decide +kernel) cover119.1)))
                  (join
                    (direct 230748167 233759843 308 (by decide +kernel))
                    (join
                      (direct 233759843 236820487 309 (by decide +kernel))
                      (direct 236820487 239911089 310 (by decide +kernel)))))))))
        (join
          (join
            (join
              (join
                (join
                  (join
                    (direct 239911089 243031843 311 (by decide +kernel))
                    (masked 243031843 245731843 200 212 210 24 312 3 17762195830686613119 180000 15 (by decide +kernel) cover119.2.1))
                  (join
                    (masked 245731843 246182944 200 212 210 18 312 3 17762195830686613119 150367 3 (by decide +kernel) cover119.2.2)
                    (join
                      (masked 246182944 248882944 200 212 210 37 313 6 17762195830686613119 180000 15 (by decide +kernel) (by decide +kernel))
                      (masked 248882944 249260801 200 212 210 24 313 4 17762195830686613119 125953 3 (by decide +kernel) cover121.1))))
                (join
                  (join
                    (direct 249260801 252576973 314 (by decide +kernel))
                    (join
                      (direct 252576973 255820296 315 (by decide +kernel))
                      (direct 255820296 259094754 316 (by decide +kernel))))
                  (join
                    (direct 259094754 262400546 317 (by decide +kernel))
                    (join
                      (direct 262400546 265737872 318 (by decide +kernel))
                      (direct 265737872 269106931 319 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 269106931 272507925 320 (by decide +kernel))
                    (direct 272507925 275941053 321 (by decide +kernel)))
                  (join
                    (direct 275941053 279406518 322 (by decide +kernel))
                    (join
                      (direct 279406518 282904523 323 (by decide +kernel))
                      (direct 282904523 286435270 324 (by decide +kernel)))))
                (join
                  (join
                    (direct 286435270 289998963 325 (by decide +kernel))
                    (join
                      (direct 289998963 293595806 326 (by decide +kernel))
                      (direct 293595806 297226005 327 (by decide +kernel))))
                  (join
                    (direct 297226005 300889765 328 (by decide +kernel))
                    (join
                      (direct 300889765 304587291 329 (by decide +kernel))
                      (direct 304587291 308318792 330 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 308318792 312084474 331 (by decide +kernel))
                    (direct 312084474 315884546 332 (by decide +kernel)))
                  (join
                    (direct 315884546 319719216 333 (by decide +kernel))
                    (join
                      (direct 319719216 323588693 334 (by decide +kernel))
                      (direct 323588693 327493188 335 (by decide +kernel)))))
                (join
                  (join
                    (direct 327493188 331432912 336 (by decide +kernel))
                    (join
                      (direct 331432912 335408075 337 (by decide +kernel))
                      (direct 335408075 339418889 338 (by decide +kernel))))
                  (join
                    (direct 339418889 343465567 339 (by decide +kernel))
                    (join
                      (direct 343465567 347548323 340 (by decide +kernel))
                      (direct 347548323 351667369 341 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 351667369 355822921 342 (by decide +kernel))
                    (direct 355822921 360015193 343 (by decide +kernel)))
                  (join
                    (direct 360015193 364244401 344 (by decide +kernel))
                    (join
                      (direct 364244401 368510761 345 (by decide +kernel))
                      (direct 368510761 372814491 346 (by decide +kernel)))))
                (join
                  (join
                    (direct 372814491 377155807 347 (by decide +kernel))
                    (join
                      (direct 377155807 381534929 348 (by decide +kernel))
                      (direct 381534929 385952075 349 (by decide +kernel))))
                  (join
                    (direct 385952075 390407464 350 (by decide +kernel))
                    (join
                      (masked 390407464 393107464 200 212 210 15 351 3 18297560128404979197 180000 15 (by decide +kernel) cover121.2.1)
                      (masked 393107464 393646186 200 212 210 15 351 3 18297560128404979197 179574 3 (by decide +kernel) cover121.2.2.1)))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 393646186 394901316 200 212 210 18 352 4 18302063728033398269 179305 7 (by decide +kernel) cover121.2.2.2)
                    (masked 394901316 397601316 200 212 210 18 352 4 18302063659313921517 180000 15 (by decide +kernel) cover122.1))
                  (join
                    (masked 397601316 398138536 200 212 210 18 352 4 18302063659313921517 179074 3 (by decide +kernel) cover122.2.1)
                    (join
                      (direct 398138536 404005296 353 (by decide +kernel))
                      (direct 404005296 408615866 354 (by decide +kernel)))))
                (join
                  (join
                    (direct 408615866 413265786 355 (by decide +kernel))
                    (join
                      (direct 413265786 417955280 356 (by decide +kernel))
                      (direct 417955280 422684571 357 (by decide +kernel))))
                  (join
                    (direct 422684571 427453885 358 (by decide +kernel))
                    (join
                      (direct 427453885 432263445 359 (by decide +kernel))
                      (direct 432263445 437113478 360 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 437113478 442004211 361 (by decide +kernel))
                    (direct 442004211 446935870 362 (by decide +kernel)))
                  (join
                    (direct 446935870 451908683 363 (by decide +kernel))
                    (join
                      (direct 451908683 456922878 364 (by decide +kernel))
                      (direct 456922878 461978685 365 (by decide +kernel)))))
                (join
                  (join
                    (direct 461978685 467076333 366 (by decide +kernel))
                    (join
                      (direct 467076333 472216051 367 (by decide +kernel))
                      (direct 472216051 477398072 368 (by decide +kernel))))
                  (join
                    (direct 477398072 482622626 369 (by decide +kernel))
                    (join
                      (direct 482622626 487889946 370 (by decide +kernel))
                      (direct 487889946 493200264 371 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 493200264 498553813 372 (by decide +kernel))
                    (direct 498553813 503950828 373 (by decide +kernel)))
                  (join
                    (direct 503950828 509391544 374 (by decide +kernel))
                    (join
                      (direct 509391544 514876195 375 (by decide +kernel))
                      (direct 514876195 520405017 376 (by decide +kernel)))))
                (join
                  (join
                    (direct 520405017 525978247 377 (by decide +kernel))
                    (join
                      (direct 525978247 531596123 378 (by decide +kernel))
                      (direct 531596123 537258881 379 (by decide +kernel))))
                  (join
                    (direct 537258881 542966761 380 (by decide +kernel))
                    (join
                      (direct 542966761 548720001 381 (by decide +kernel))
                      (direct 548720001 554518841 382 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 554518841 560363521 383 (by decide +kernel))
                    (direct 560363521 566254283 384 (by decide +kernel)))
                  (join
                    (direct 566254283 572191367 385 (by decide +kernel))
                    (join
                      (direct 572191367 578175017 386 (by decide +kernel))
                      (direct 578175017 584205475 387 (by decide +kernel)))))
                (join
                  (join
                    (direct 584205475 590282984 388 (by decide +kernel))
                    (join
                      (direct 590282984 596407788 389 (by decide +kernel))
                      (masked 596407788 599107788 200 212 210 24 390 3 18338647237275416319 180000 15 (by decide +kernel) cover122.2.2)))
                  (join
                    (masked 599107788 599297441 200 212 210 15 390 3 18338647237275416319 94827 2 (by decide +kernel) cover123.1)
                    (join
                      (masked 599297441 601997441 200 212 210 37 391 4 18338656583124254463 180000 15 (by decide +kernel) cover123.2)
                      (masked 601997441 602580133 200 212 210 24 391 4 18338656583124254463 145673 4 (by decide +kernel) (by decide +kernel))))))))))
      (join
        (join
          (join
            (join
              (join
                (join
                  (join
                    (masked 602580133 605280133 200 212 210 37 391 6 17762195830686613119 180000 15 (by decide +kernel) (by decide +kernel))
                    (masked 605280133 605451921 200 212 210 18 391 4 17762195830686613119 171788 1 (by decide +kernel) cover126.1))
                  (join
                    (direct 605451921 615068426 392 (by decide +kernel))
                    (join
                      (direct 615068426 621384866 393 (by decide +kernel))
                      (direct 621384866 627749832 394 (by decide +kernel)))))
                (join
                  (join
                    (direct 627749832 634163571 395 (by decide +kernel))
                    (join
                      (direct 634163571 640626333 396 (by decide +kernel))
                      (direct 640626333 647138365 397 (by decide +kernel))))
                  (join
                    (direct 647138365 653699918 398 (by decide +kernel))
                    (join
                      (direct 653699918 660311243 399 (by decide +kernel))
                      (direct 660311243 666972590 400 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 666972590 673684211 401 (by decide +kernel))
                    (direct 673684211 680446358 402 (by decide +kernel)))
                  (join
                    (direct 680446358 687259285 403 (by decide +kernel))
                    (join
                      (direct 687259285 694123245 404 (by decide +kernel))
                      (direct 694123245 701038491 405 (by decide +kernel)))))
                (join
                  (join
                    (direct 701038491 708005280 406 (by decide +kernel))
                    (join
                      (direct 708005280 715023866 407 (by decide +kernel))
                      (direct 715023866 722094506 408 (by decide +kernel))))
                  (join
                    (direct 722094506 729217456 409 (by decide +kernel))
                    (join
                      (direct 729217456 736392973 410 (by decide +kernel))
                      (direct 736392973 743621316 411 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 743621316 750902744 412 (by decide +kernel))
                    (direct 750902744 758237515 413 (by decide +kernel)))
                  (join
                    (direct 758237515 765625889 414 (by decide +kernel))
                    (join
                      (direct 765625889 773068127 415 (by decide +kernel))
                      (direct 773068127 780564491 416 (by decide +kernel)))))
                (join
                  (join
                    (direct 780564491 788115241 417 (by decide +kernel))
                    (join
                      (direct 788115241 795720641 418 (by decide +kernel))
                      (direct 795720641 803380953 419 (by decide +kernel))))
                  (join
                    (direct 803380953 811096441 420 (by decide +kernel))
                    (join
                      (direct 811096441 818867369 421 (by decide +kernel))
                      (direct 818867369 826694003 422 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 826694003 834576607 423 (by decide +kernel))
                    (direct 834576607 842515449 424 (by decide +kernel)))
                  (join
                    (direct 842515449 850510795 425 (by decide +kernel))
                    (join
                      (direct 850510795 858562912 426 (by decide +kernel))
                      (direct 858562912 866672068 427 (by decide +kernel)))))
                (join
                  (join
                    (direct 866672068 874838533 428 (by decide +kernel))
                    (join
                      (masked 874838533 876615642 200 212 210 15 429 3 18302063659313921517 177711 10 (by decide +kernel) cover126.2.1)
                      (masked 876615642 879315642 200 212 210 18 430 4 18302063728033398269 180000 15 (by decide +kernel) cover126.2.2)))
                  (join
                    (masked 879315642 882015642 200 212 210 18 430 4 18302063728033398269 180000 15 (by decide +kernel) cover127.1)
                    (join
                      (masked 882015642 883062576 200 212 210 18 430 4 18302063728033398269 174489 6 (by decide +kernel) cover127.2.1)
                      (masked 883062576 884798696 200 212 210 18 430 4 18297560128404979197 173612 10 (by decide +kernel) cover127.2.2)))))))
          (join
            (join
              (join
                (join
                  (join
                    (direct 884798696 899684474 431 (by decide +kernel))
                    (direct 899684474 908082872 432 (by decide +kernel)))
                  (join
                    (direct 908082872 916539931 433 (by decide +kernel))
                    (join
                      (direct 916539931 925055925 434 (by decide +kernel))
                      (direct 925055925 933631125 435 (by decide +kernel)))))
                (join
                  (join
                    (direct 933631125 942265806 436 (by decide +kernel))
                    (join
                      (direct 942265806 950960243 437 (by decide +kernel))
                      (direct 950960243 959714710 438 (by decide +kernel))))
                  (join
                    (direct 959714710 968529483 439 (by decide +kernel))
                    (join
                      (direct 968529483 977404838 440 (by decide +kernel))
                      (direct 977404838 986341053 441 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 986341053 995338405 442 (by decide +kernel))
                    (direct 995338405 1004397171 443 (by decide +kernel)))
                  (join
                    (direct 1004397171 1013517632 444 (by decide +kernel))
                    (join
                      (direct 1013517632 1022700066 445 (by decide +kernel))
                      (direct 1022700066 1031944754 446 (by decide +kernel)))))
                (join
                  (join
                    (direct 1031944754 1041251976 447 (by decide +kernel))
                    (join
                      (direct 1041251976 1050622013 448 (by decide +kernel))
                      (direct 1050622013 1060055148 449 (by decide +kernel))))
                  (join
                    (direct 1060055148 1069551664 450 (by decide +kernel))
                    (join
                      (direct 1069551664 1079111843 451 (by decide +kernel))
                      (direct 1079111843 1088735969 452 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 1088735969 1098424327 453 (by decide +kernel))
                    (direct 1098424327 1108177203 454 (by decide +kernel)))
                  (join
                    (direct 1108177203 1117994881 455 (by decide +kernel))
                    (join
                      (direct 1117994881 1127877649 456 (by decide +kernel))
                      (direct 1127877649 1137825793 457 (by decide +kernel)))))
                (join
                  (join
                    (direct 1137825793 1147839601 458 (by decide +kernel))
                    (join
                      (direct 1147839601 1157919361 459 (by decide +kernel))
                      (direct 1157919361 1168065363 460 (by decide +kernel))))
                  (join
                    (direct 1168065363 1178277895 461 (by decide +kernel))
                    (join
                      (direct 1178277895 1188557249 462 (by decide +kernel))
                      (direct 1188557249 1209317584 464 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 1209317584 1230348701 466 (by decide +kernel))
                    (direct 1230348701 1240966536 468 (by decide +kernel)))
                  (join
                    (masked 1240966536 1243666536 200 212 210 48 469 8 18374676584050194175 180000 15 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 1243666536 1246366536 200 212 210 37 469 6 18374676584050194175 180000 15 (by decide +kernel) (by decide +kernel))
                      (masked 1246366536 1249066536 200 212 210 37 469 6 18374676584050194175 180000 15 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 1249066536 1251200257 200 212 210 37 469 6 18374676584050194175 177811 12 (by decide +kernel) (by decide +kernel))
                    (join
                      (direct 1251200257 1273232672 470 (by decide +kernel))
                      (direct 1273232672 1295090245 472 (by decide +kernel))))
                  (join
                    (direct 1295090245 1317228038 474 (by decide +kernel))
                    (join
                      (direct 1317228038 1339648438 476 (by decide +kernel))
                      (direct 1339648438 1362353838 478 (by decide +kernel)))))))))
        (join
          (join
            (join
              (join
                (join
                  (join
                    (direct 1362353838 1385346645 480 (by decide +kernel))
                    (direct 1385346645 1408629272 482 (by decide +kernel)))
                  (join
                    (direct 1408629272 1432204146 484 (by decide +kernel))
                    (join
                      (direct 1432204146 1456073701 486 (by decide +kernel))
                      (direct 1456073701 1480240384 488 (by decide +kernel)))))
                (join
                  (join
                    (direct 1480240384 1504706649 490 (by decide +kernel))
                    (join
                      (direct 1504706649 1529474963 492 (by decide +kernel))
                      (direct 1529474963 1554547801 494 (by decide +kernel))))
                  (join
                    (direct 1554547801 1579927649 496 (by decide +kernel))
                    (join
                      (direct 1579927649 1605617003 498 (by decide +kernel))
                      (direct 1605617003 1631618369 500 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 1631618369 1657934264 502 (by decide +kernel))
                    (direct 1657934264 1684567213 504 (by decide +kernel)))
                  (join
                    (direct 1684567213 1711519754 506 (by decide +kernel))
                    (join
                      (masked 1711519754 1714219754 200 212 210 18 508 4 18302063728033398269 180000 15 (by decide +kernel) cover132.1)
                      (masked 1714219754 1716919754 200 212 210 18 508 4 18302063728033398269 180000 15 (by decide +kernel) cover132.2))))
                (join
                  (join
                    (masked 1716919754 1719619754 200 212 210 18 508 4 18302063728033398269 180000 15 (by decide +kernel) cover133.1)
                    (join
                      (masked 1719619754 1721101656 200 212 210 18 508 4 18302063728033398269 164656 9 (by decide +kernel) cover133.2.1)
                      (direct 1721101656 1752553371 509 (by decide +kernel))))
                  (join
                    (direct 1752553371 1780316053 511 (by decide +kernel))
                    (join
                      (direct 1780316053 1808407283 513 (by decide +kernel))
                      (direct 1808407283 1836829643 515 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 1836829643 1865585725 517 (by decide +kernel))
                    (direct 1865585725 1894678131 519 (by decide +kernel)))
                  (join
                    (direct 1894678131 1924109474 521 (by decide +kernel))
                    (join
                      (direct 1924109474 1953882376 523 (by decide +kernel))
                      (direct 1953882376 1983999468 525 (by decide +kernel)))))
                (join
                  (join
                    (direct 1983999468 2014463395 527 (by decide +kernel))
                    (join
                      (direct 2014463395 2045276807 529 (by decide +kernel))
                      (direct 2045276807 2076442369 531 (by decide +kernel))))
                  (join
                    (direct 2076442369 2107962753 533 (by decide +kernel))
                    (join
                      (direct 2107962753 2139840641 535 (by decide +kernel))
                      (direct 2139840641 2172078727 537 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 2172078727 2204679715 539 (by decide +kernel))
                    (direct 2204679715 2237646316 541 (by decide +kernel)))
                  (join
                    (direct 2237646316 2270981256 543 (by decide +kernel))
                    (join
                      (direct 2270981256 2304687266 545 (by decide +kernel))
                      (masked 2304687266 2304867266 200 212 210 37 547 6 18374685380134829823 180000 1 (by decide +kernel) cover133.2.2.1))))
                (join
                  (join
                    (masked 2304867266 2305047266 200 212 210 37 547 6 18374685380134829823 180000 1 (by decide +kernel) cover133.2.2.2)
                    (join
                      (masked 2305047266 2305227266 230 245 235 20 547 4 18374685380134829823 180000 1 (by decide +kernel) (by decide +kernel))
                      (masked 2305227266 2305767266 200 212 210 37 547 6 18374685380134829823 180000 3 (by decide +kernel) cover135.1)))
                  (join
                    (masked 2305767266 2305947266 200 212 210 37 547 6 18374685380134829823 180000 1 (by decide +kernel) cover135.2)
                    (join
                      (masked 2305947266 2306127266 230 245 235 20 547 4 18374685380134829823 180000 1 (by decide +kernel) (by decide +kernel))
                      (masked 2306127266 2308827266 200 212 210 37 547 6 18374685380134829823 180000 15 (by decide +kernel) (by decide +kernel))))))))
          (join
            (join
              (join
                (join
                  (join
                    (masked 2308827266 2309367266 200 212 210 37 547 6 18374685380134829823 180000 3 (by decide +kernel) (by decide +kernel))
                    (masked 2309367266 2309547266 230 245 235 20 547 4 18374685380134829823 180000 1 (by decide +kernel) (by decide +kernel)))
                  (join
                    (masked 2309547266 2310087266 200 212 210 37 547 6 18374685380134829823 180000 3 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 2310087266 2311141580 200 212 210 48 547 8 18374685380134829823 175719 6 (by decide +kernel) (by decide +kernel))
                      (masked 2311141580 2311668734 200 212 210 37 547 6 18374685380134829823 175718 3 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 2311668734 2311844451 230 245 235 20 547 4 18374685380134829823 175717 1 (by decide +kernel) (by decide +kernel))
                    (join
                      (masked 2311844451 2312371601 200 212 210 48 547 8 18374685380134829823 175717 3 (by decide +kernel) (by decide +kernel))
                      (direct 2312371601 2355948045 548 (by decide +kernel))))
                  (join
                    (direct 2355948045 2390593758 550 (by decide +kernel))
                    (join
                      (direct 2390593758 2425620190 552 (by decide +kernel))
                      (direct 2425620190 2461030118 554 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 2461030118 2496826333 556 (by decide +kernel))
                    (direct 2496826333 2533011632 558 (by decide +kernel)))
                  (join
                    (direct 2533011632 2569588826 560 (by decide +kernel))
                    (join
                      (direct 2569588826 2606560733 562 (by decide +kernel))
                      (direct 2606560733 2643930184 564 (by decide +kernel)))))
                (join
                  (join
                    (direct 2643930184 2681700017 566 (by decide +kernel))
                    (join
                      (direct 2681700017 2719873083 568 (by decide +kernel))
                      (direct 2719873083 2758452241 570 (by decide +kernel))))
                  (join
                    (direct 2758452241 2797440361 572 (by decide +kernel))
                    (join
                      (direct 2797440361 2836840323 574 (by decide +kernel))
                      (direct 2836840323 2876655017 576 (by decide +kernel)))))))
            (join
              (join
                (join
                  (join
                    (direct 2876655017 2916887344 578 (by decide +kernel))
                    (direct 2916887344 2957540213 580 (by decide +kernel)))
                  (join
                    (direct 2957540213 2998616546 582 (by decide +kernel))
                    (join
                      (direct 2998616546 3040119272 584 (by decide +kernel))
                      (masked 3040119272 3042819272 200 212 210 37 586 6 18302063728033398269 180000 15 (by decide +kernel) (by decide +kernel)))))
                (join
                  (join
                    (masked 3042819272 3044302456 200 212 210 37 586 6 18302063728033398269 164799 9 (by decide +kernel) (by decide +kernel))
                    (join
                      (direct 3044302456 3103179285 587 (by decide +kernel))
                      (direct 3103179285 3145760883 589 (by decide +kernel))))
                  (join
                    (direct 3145760883 3188779211 591 (by decide +kernel))
                    (join
                      (direct 3188779211 3232237245 593 (by decide +kernel))
                      (direct 3232237245 3276137971 595 (by decide +kernel))))))
              (join
                (join
                  (join
                    (direct 3276137971 3320484386 597 (by decide +kernel))
                    (direct 3320484386 3365279496 599 (by decide +kernel)))
                  (join
                    (direct 3365279496 3410526316 601 (by decide +kernel))
                    (join
                      (direct 3410526316 3456227875 603 (by decide +kernel))
                      (direct 3456227875 3502387207 605 (by decide +kernel)))))
                (join
                  (join
                    (direct 3502387207 3549007361 607 (by decide +kernel))
                    (join
                      (direct 3549007361 3596091393 609 (by decide +kernel))
                      (direct 3596091393 3643642369 611 (by decide +kernel))))
                  (join
                    (direct 3643642369 3691663367 613 (by decide +kernel))
                    (join
                      (direct 3691663367 3740157475 615 (by decide +kernel))
                      (direct 3740157475 3750000000 618 (by decide +kernel))))))))))))

theorem all {n : ℕ} (h16 : ¬16 ∣ n) (h28 : n ≠ 28) : Sol n := by
  rcases lt_or_ge n 3750000000 with hl | hl
  · exact join tiny middle n (Nat.zero_le n) hl h16 h28
  · exact A522.large hl h16

end Sieve

-- Source: reductions/oeis-a279522.R1.lean

/-!
# Reduction of A279522 (descent by 4, and the numbers `16^k * 28`)

A sum of four squares that is `0 mod 8` has all four terms even. So a representation of
`16 N` with `N` even halves twice to a representation of `N` (the linear form drops by a factor
`4`, and `4L` is a square only if `L` is). Conversely a representation of `m` scales by `4` to
one of `16 m`. With the finite check that `28` has no representation, this proves that no
`16^k * 28` is represented, and reduces the rest to `16 ∤ n`, `n ≠ 28`, split by parity.
-/

namespace OMA.R_oeis_a279522_R1

open OMA.S_oeis_a279522

/-- Odd `n` have a representation. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ∃ w x y z : ℕ, P n w x y z

/-- Even `n` with `16 ∤ n` and `n ≠ 28` have a representation. -/
def H2 : Prop := ∀ n : ℕ, Even n → ¬ 16 ∣ n → n ≠ 28 → ∃ w x y z : ℕ, P n w x y z

theorem chk28 : ∀ w < 6, ∀ x < 6, ∀ y < 6, ∀ z < 6, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 28 →
    ¬ IsSquare (w + 2 * x + 3 * y + 5 * z) := by decide +kernel

theorem mod8 : ∀ a b c d : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0 ∧ 4 * d = 0 := by decide +kernel

theorem even_of_four (v : ℕ) (h : (4 : ZMod 8) * (v : ZMod 8) = 0) : 2 ∣ v := by
  have : ((4 * v : ℕ) : ZMod 8) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at this
  omega

theorem all_even (w x y z : ℕ) (h : 8 ∣ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ w ∧ 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have h0 : ((w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 8) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  obtain ⟨h1, h2, h3, h4⟩ := mod8 _ _ _ _ h0
  exact ⟨even_of_four _ h1, even_of_four _ h2, even_of_four _ h3, even_of_four _ h4⟩

theorem sq_of_four (L : ℕ) (h : IsSquare (4 * L)) : IsSquare L := by
  obtain ⟨s, hs⟩ := h
  have h2 : 2 ∣ s * s := ⟨2 * L, by omega⟩
  obtain ⟨t, rfl⟩ := (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.elim id id
  exact ⟨t, by nlinarith⟩

theorem down (N w x y z : ℕ) (hN : 2 ∣ N) (hP : P (16 * N) w x y z) :
    ∃ w x y z : ℕ, P N w x y z := by
  obtain ⟨he, hs⟩ := hP
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := all_even w x y z (by omega)
  have he2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * N := by nlinarith
  obtain ⟨⟨e, rfl⟩, ⟨f, rfl⟩, ⟨g, rfl⟩, ⟨k, rfl⟩⟩ := all_even a b c d (by omega)
  refine ⟨e, f, g, k, by nlinarith, sq_of_four _ ?_⟩
  have : 2 * (2 * e) + 2 * (2 * (2 * f)) + 3 * (2 * (2 * g)) + 5 * (2 * (2 * k)) =
      4 * (e + 2 * f + 3 * g + 5 * k) := by ring
  rw [← this]; exact hs

theorem up (m w x y z : ℕ) (hP : P m w x y z) : P (16 * m) (4 * w) (4 * x) (4 * y) (4 * z) := by
  obtain ⟨he, r, hr⟩ := hP
  refine ⟨by rw [← he]; ring, 2 * r, ?_⟩
  have : 4 * w + 2 * (4 * x) + 3 * (4 * y) + 5 * (4 * z) = 4 * (w + 2 * x + 3 * y + 5 * z) := by
    ring
  rw [this, hr]; ring

theorem lt_of_sq (n B v : ℕ) (hB : n < B ^ 2) (hv : v ^ 2 ≤ n) : v < B := by
  by_contra h; push Not at h
  have : B ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
  omega

theorem none_28 (w x y z : ℕ) (hP : P 28 w x y z) : False := by
  obtain ⟨he, hs⟩ := hP
  exact chk28 w (lt_of_sq 28 6 w (by norm_num) (by omega)) x (lt_of_sq 28 6 x (by norm_num) (by omega))
    y (lt_of_sq 28 6 y (by norm_num) (by omega)) z (lt_of_sq 28 6 z (by norm_num) (by omega)) he hs

theorem none_pow (k : ℕ) : ∀ w x y z : ℕ, ¬ P (16 ^ k * 28) w x y z := by
  induction k with
  | zero => intro w x y z hP; simp at hP; exact none_28 w x y z hP
  | succ k ih =>
    intro w x y z hP
    rw [pow_succ, show 16 ^ k * 16 * 28 = 16 * (16 ^ k * 28) by ring] at hP
    obtain ⟨a, b, c, d, h⟩ := down _ w x y z ⟨16 ^ k * 14, by ring⟩ hP
    exact ih a b c d h

theorem pos_iff (n : ℕ) : a n = 0 ↔ ¬ ∃ w x y z : ℕ, P n w x y z := by
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    refine Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet ?_
    rintro ⟨w, x, y, z⟩ ⟨he, -⟩
    dsimp only at he
    have hw := Nat.le_self_pow two_ne_zero w
    have hx := Nat.le_self_pow two_ne_zero x
    have hy := Nat.le_self_pow two_ne_zero y
    have hz := Nat.le_self_pow two_ne_zero z
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  unfold a
  rw [Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨w, x, y, z, hP⟩; exact h ⟨w, x, y, z⟩ hP
  · rintro h ⟨w, x, y, z⟩ hP; exact h ⟨w, x, y, z, hP⟩

theorem main : H1 → H2 → (∀ n : ℕ, a n = 0 ↔ ∃ k : ℕ, n = 16 ^ k * 28) := by
  intro h1 h2 n
  rw [pos_iff]
  constructor
  · intro hno
    by_contra hk
    apply hno
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h16 : 16 ∣ n
      · obtain ⟨m, rfl⟩ := h16
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨0, 0, 0, 0, by norm_num, ⟨0, rfl⟩⟩
        have hk' : ¬ ∃ k : ℕ, m = 16 ^ k * 28 := by
          rintro ⟨k, rfl⟩; exact hk ⟨k + 1, by ring⟩
        obtain ⟨w, x, y, z, hP⟩ := ih m (by omega) (fun h => by
          obtain ⟨w, x, y, z, hP⟩ := h
          exact hno ⟨_, _, _, _, up m w x y z hP⟩) hk'
        exact ⟨_, _, _, _, up m w x y z hP⟩
      · have h28 : n ≠ 28 := fun h => hk ⟨0, by simp [h]⟩
        rcases Nat.even_or_odd n with he | ho
        · exact h2 n he h16 h28
        · exact h1 n ho
  · rintro ⟨k, rfl⟩ ⟨w, x, y, z, hP⟩
    exact none_pow k w x y z hP

end OMA.R_oeis_a279522_R1

theorem OMA.solution : type_of% @OMA.S_oeis_a279522.main := by
  apply OMA.R_oeis_a279522_R1.main
  · rintro n ⟨k,hk⟩
    exact Sieve.all (by omega) (by omega)
  · intro n _ h16 h28
    exact Sieve.all h16 h28
