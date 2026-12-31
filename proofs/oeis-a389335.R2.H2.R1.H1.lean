import OMAReductions.R_oeis_a389335_R2_H2_R1

/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

def ChordCycle : Prop :=
  ∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a

namespace Chords

namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a


private def col (e : Edge) (a b : I) := if a.val ≤ b.val then e a b else e b a
private theorem flip (e : Edge) (s : ∀ i j, e i j = e j i)
    {i j : I} {k : Bool} (h : col e i j = k) : e i j = k := by
  unfold col at h
  split at h
  · exact h
  · exact (s i j).trans h

private theorem w (e : Edge) (s : ∀ i j, e i j = e j i)
    (a b c d f : I) {k : Bool} (v : decide (valid a b c d f) = true)
    (ab : col e a b = k) (bc : col e b c = k) (cd : col e c d = k)
    (df : col e d f = k) (fa : col e f a = k) : Win e :=
  ⟨a,b,c,d,f,of_decide_eq_true v,(flip e s ab).trans (flip e s bc).symm,
    (flip e s ab).trans (flip e s cd).symm,(flip e s ab).trans (flip e s df).symm,
    (flip e s ab).trans (flip e s fa).symm⟩

private theorem b (e : Edge) (x y : I)
    (l : e x y = e 0 2 → Win e)
    (r : e x y = (!(e 0 2)) → Win e) : Win e := by
  by_cases h : e x y = e 0 2
  · exact l h
  · apply r
    revert h
    cases e x y <;> cases e 0 2 <;> decide

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 8192 in
theorem chord (e : Edge) (s : ∀ i j, e i j = e j i) : Win e :=
  let z : e 0 2 = e 0 2 := rfl
  b e 0 3 (fun a=>b e 2 8 (fun c=>b e 3 8 (fun d=>b e 0 6 (fun f=>b e 2 6 (fun g=>w e s 0 3 8 2 6 rfl a d c g f)
  (fun g=>b e 3 6 (fun h=>w e s 0 2 8 3 6 rfl z c d h f)
  (fun h=>b e 2 5 (fun i=>b e 0 5 (fun j=>w e s 0 3 8 2 5 rfl a d c i j)
  (fun j=>b e 5 8 (fun l=>w e s 0 2 5 8 3 rfl z i l d a)
  (fun l=>b e 1 3 (fun m=>b e 1 5 (fun n=>w e s 0 2 5 1 3 rfl z i n m a)
  (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 3 rfl z c o m a)
  (fun o=>b e 4 7 (fun p=>b e 4 8 (fun q=>b e 1 7 (fun r=>w e s 1 3 8 4 7 rfl m d q p r)
  (fun r=>b e 0 7 (fun t=>w e s 0 2 8 4 7 rfl z c q p t)
  (fun t=>w e s 0 5 8 1 7 rfl j l o r t)))
  (fun q=>b e 0 4 (fun r=>b e 2 4 (fun t=>w e s 0 3 8 2 4 rfl a d c t r)
  (fun t=>b e 1 7 (fun u=>w e s 0 3 1 7 4 rfl a m u p r)
  (fun u=>b e 2 7 (fun v=>b e 0 7 (fun x=>w e s 0 3 8 2 7 rfl a d c v x)
  (fun x=>w e s 0 5 8 1 7 rfl j l o u x))
  (fun v=>w e s 1 7 2 4 8 rfl u v t q o))))
  (fun r=>w e s 0 4 8 1 5 rfl r q o n j)))
  (fun p=>b e 1 4 (fun q=>b e 2 4 (fun r=>w e s 0 2 4 1 3 rfl z r q m a)
  (fun r=>b e 3 7 (fun t=>b e 5 7 (fun u=>w e s 0 2 5 7 3 rfl z i u t a)
  (fun u=>b e 4 8 (fun v=>b e 1 7 (fun x=>w e s 1 4 8 3 7 rfl q v d t x)
  (fun x=>b e 4 6 (fun y=>w e s 0 2 8 4 6 rfl z c v y f)
  (fun y=>b e 3 5 (fun A=>b e 0 7 (fun B=>w e s 0 2 5 3 7 rfl z i A t B)
  (fun B=>w e s 0 5 8 1 7 rfl j l o x B))
  (fun A=>w e s 3 5 7 4 6 rfl A u p y h))))
  (fun v=>w e s 1 5 7 4 8 rfl n u p v o)))
  (fun t=>w e s 2 4 7 3 6 rfl r p t h g)))
  (fun q=>b e 5 7 (fun r=>b e 3 7 (fun t=>w e s 0 2 5 7 3 rfl z i r t a)
  (fun t=>b e 2 4 (fun u=>b e 3 5 (fun v=>b e 0 4 (fun x=>w e s 0 3 5 2 4 rfl a v i u x)
  (fun x=>w e s 0 4 1 8 5 rfl x q o l j))
  (fun v=>w e s 1 4 7 3 5 rfl q p t v n))
  (fun u=>w e s 2 4 7 3 6 rfl u p t h g)))
  (fun r=>w e s 1 4 7 5 8 rfl q p r l o))))))
  (fun m=>b e 3 7 (fun n=>b e 5 7 (fun o=>w e s 0 2 5 7 3 rfl z i o n a)
  (fun o=>b e 0 7 (fun p=>w e s 0 2 8 3 7 rfl z c d n p)
  (fun p=>b e 1 4 (fun q=>b e 0 4 (fun r=>b e 1 8 (fun t=>w e s 0 2 8 1 4 rfl z c t q r)
  (fun t=>b e 1 7 (fun u=>w e s 0 3 7 1 4 rfl a n u q r)
  (fun u=>w e s 0 5 8 1 7 rfl j l t u p)))
  (fun r=>b e 4 8 (fun t=>b e 1 7 (fun u=>w e s 1 4 8 3 7 rfl q t d n u)
  (fun u=>b e 1 5 (fun v=>w e s 1 4 8 2 5 rfl q t c i v)
  (fun v=>b e 2 7 (fun x=>b e 1 8 (fun y=>b e 4 7 (fun A=>w e s 1 4 7 2 8 rfl q A x c y)
  (fun A=>w e s 0 4 7 1 5 rfl r A u v j))
  (fun y=>w e s 0 5 8 1 7 rfl j l y u p))
  (fun x=>w e s 1 3 6 2 7 rfl m h g x u))))
  (fun t=>w e s 0 4 8 5 7 rfl r t l o p)))
  (fun q=>b e 2 4 (fun r=>b e 4 7 (fun t=>w e s 0 2 4 7 3 rfl z r t n a)
  (fun t=>b e 4 8 (fun u=>w e s 0 2 4 8 3 rfl z r u d a)
  (fun u=>w e s 0 5 8 4 7 rfl j l u t p)))
  (fun r=>w e s 1 3 6 2 4 rfl m h g r q)))))
  (fun n=>b e 4 8 (fun o=>b e 4 6 (fun p=>w e s 0 2 8 4 6 rfl z c o p f)
  (fun p=>b e 2 4 (fun q=>w e s 0 2 4 8 3 rfl z q o d a)
  (fun q=>b e 4 7 (fun r=>b e 5 7 (fun t=>w e s 2 5 7 4 8 rfl i t r o c)
  (fun t=>b e 2 7 (fun u=>b e 1 8 (fun v=>b e 1 4 (fun x=>w e s 1 4 7 2 8 rfl x r u c v)
  (fun x=>w e s 1 3 6 2 4 rfl m h g q x))
  (fun v=>w e s 1 3 7 5 8 rfl m n t l v))
  (fun u=>w e s 2 4 6 3 7 rfl q p h n u)))
  (fun r=>w e s 2 4 7 3 6 rfl q r n h g))))
  (fun o=>b e 1 8 (fun p=>b e 1 6 (fun q=>w e s 0 2 8 1 6 rfl z c p q f)
  (fun q=>b e 2 7 (fun r=>b e 0 7 (fun t=>w e s 0 3 8 2 7 rfl a d c r t)
  (fun t=>b e 4 7 (fun u=>b e 1 4 (fun v=>w e s 1 4 7 2 8 rfl v u r c p)
  (fun v=>b e 4 6 (fun x=>w e s 0 2 7 4 6 rfl z r u x f)
  (fun x=>b e 1 5 (fun y=>b e 1 7 (fun A=>b e 2 4 (fun B=>w e s 1 5 2 4 7 rfl y i B u A)
  (fun B=>w e s 1 3 6 2 4 rfl m h g B v))
  (fun A=>w e s 1 4 6 3 7 rfl v x h n A))
  (fun y=>w e s 0 5 1 3 7 rfl j y m n t))))
  (fun u=>w e s 0 5 8 4 7 rfl j l o u t)))
  (fun r=>w e s 1 3 7 2 6 rfl m n r g q)))
  (fun p=>b e 5 7 (fun q=>b e 4 7 (fun r=>b e 4 6 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 4 6 rfl z u r t f)
  (fun u=>b e 1 6 (fun v=>b e 1 5 (fun x=>w e s 0 2 5 1 6 rfl z i x v f)
  (fun x=>b e 0 7 (fun y=>b e 1 4 (fun A=>w e s 0 6 1 4 7 rfl f v A r y)
  (fun A=>b e 0 4 (fun B=>w e s 0 2 5 7 4 rfl z i q r B)
  (fun B=>w e s 0 4 1 8 5 rfl B A p l j)))
  (fun y=>w e s 0 5 1 3 7 rfl j x m n y)))
  (fun v=>w e s 1 3 7 2 6 rfl m n u g v)))
  (fun t=>w e s 1 3 6 4 8 rfl m h t o p))
  (fun r=>w e s 1 3 7 4 8 rfl m n r o p))
  (fun q=>w e s 1 3 7 5 8 rfl m n q l p))))))))
  (fun i=>b e 1 8 (fun j=>b e 1 6 (fun l=>w e s 0 2 8 1 6 rfl z c j l f)
  (fun l=>b e 1 3 (fun m=>w e s 0 2 8 1 3 rfl z c j m a)
  (fun m=>b e 1 5 (fun n=>b e 3 5 (fun o=>b e 0 5 (fun p=>w e s 0 2 8 1 5 rfl z c j n p)
  (fun p=>b e 5 8 (fun q=>w e s 0 2 8 5 3 rfl z c q o a)
  (fun q=>b e 4 7 (fun r=>b e 5 7 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 5 3 rfl z u t o a)
  (fun u=>b e 1 7 (fun v=>w e s 1 7 5 3 8 rfl v t o d j)
  (fun v=>w e s 1 3 6 2 7 rfl m h g u v)))
  (fun t=>b e 3 7 (fun u=>b e 2 4 (fun v=>w e s 0 2 4 7 3 rfl z v r u a)
  (fun v=>b e 1 4 (fun x=>w e s 1 4 7 3 5 rfl x r u o n)
  (fun x=>w e s 1 3 6 2 4 rfl m h g v x)))
  (fun u=>w e s 2 5 7 3 6 rfl i t u h g)))
  (fun r=>b e 2 7 (fun t=>b e 5 7 (fun u=>w e s 0 2 7 5 3 rfl z t u o a)
  (fun u=>b e 4 6 (fun v=>b e 1 7 (fun x=>b e 4 8 (fun y=>w e s 0 2 8 4 6 rfl z c y v f)
  (fun y=>b e 0 7 (fun A=>w e s 0 2 8 1 7 rfl z c j x A)
  (fun A=>w e s 0 5 8 4 7 rfl p q y r A)))
  (fun x=>w e s 1 6 2 5 7 rfl l g i u x))
  (fun v=>w e s 2 5 7 4 6 rfl i u r v g)))
  (fun t=>b e 4 8 (fun u=>b e 1 4 (fun v=>w e s 1 4 8 3 5 rfl v u d o n)
  (fun v=>w e s 1 4 7 2 6 rfl v r t g l))
  (fun u=>w e s 2 5 8 4 7 rfl i q u r t))))))
  (fun o=>w e s 1 3 5 2 6 rfl m o i g l))
  (fun n=>w e s 1 3 6 2 5 rfl m h g i n))))
  (fun j=>b e 2 4 (fun l=>b e 0 4 (fun m=>w e s 0 3 8 2 4 rfl a d c l m)
  (fun m=>b e 4 8 (fun n=>w e s 0 2 4 8 3 rfl z l n d a)
  (fun n=>b e 5 8 (fun o=>b e 3 5 (fun p=>w e s 0 2 8 5 3 rfl z c o p a)
  (fun p=>b e 1 3 (fun q=>b e 5 7 (fun r=>b e 1 7 (fun t=>w e s 1 3 8 5 7 rfl q d o r t)
  (fun t=>b e 0 7 (fun u=>w e s 0 2 8 5 7 rfl z c o r u)
  (fun u=>w e s 0 4 8 1 7 rfl m n j t u)))
  (fun r=>b e 2 7 (fun t=>b e 3 7 (fun u=>b e 1 7 (fun v=>w e s 0 2 7 1 3 rfl z t v q a)
  (fun v=>b e 0 7 (fun x=>w e s 0 2 8 3 7 rfl z c d u x)
  (fun x=>w e s 0 4 8 1 7 rfl m n j v x)))
  (fun u=>w e s 2 5 7 3 6 rfl i r u h g))
  (fun t=>w e s 2 6 3 5 7 rfl g h p r t)))
  (fun q=>b e 4 6 (fun r=>b e 1 5 (fun t=>b e 1 4 (fun u=>w e s 1 4 2 8 5 rfl u l c o t)
  (fun u=>b e 1 6 (fun v=>b e 0 5 (fun x=>b e 1 7 (fun y=>b e 5 7 (fun A=>w e s 0 5 7 1 6 rfl x A y v f)
  (fun A=>b e 2 7 (fun B=>w e s 0 2 7 1 5 rfl z B y t x)
  (fun B=>w e s 2 6 3 5 7 rfl g h p A B)))
  (fun y=>b e 2 7 (fun A=>b e 4 7 (fun B=>w e s 0 2 7 4 6 rfl z A B r f)
  (fun B=>b e 3 7 (fun C=>b e 0 7 (fun D=>w e s 0 2 8 3 7 rfl z c d C D)
  (fun D=>w e s 0 4 8 1 7 rfl m n j y D))
  (fun C=>w e s 1 3 7 4 8 rfl q C B n j)))
  (fun A=>w e s 1 3 5 2 7 rfl q p i A y)))
  (fun x=>w e s 0 4 1 3 5 rfl m u q p x))
  (fun v=>w e s 1 3 5 2 6 rfl q p i g v)))
  (fun t=>w e s 1 3 6 2 5 rfl q h g i t))
  (fun r=>w e s 1 3 6 4 8 rfl q h r n j))))
  (fun o=>b e 1 6 (fun p=>b e 1 4 (fun q=>w e s 0 2 4 1 6 rfl z l q p f)
  (fun q=>b e 0 5 (fun r=>b e 3 5 (fun t=>w e s 0 2 8 3 5 rfl z c d t r)
  (fun t=>b e 1 3 (fun u=>b e 1 7 (fun v=>b e 2 7 (fun x=>w e s 0 2 7 1 3 rfl z x v u a)
  (fun x=>b e 5 7 (fun y=>w e s 0 3 1 7 5 rfl a u v y r)
  (fun y=>w e s 2 6 3 5 7 rfl g h t y x)))
  (fun v=>b e 3 7 (fun x=>b e 0 7 (fun y=>w e s 0 2 8 3 7 rfl z c d x y)
  (fun y=>w e s 0 4 8 1 7 rfl m n j v y))
  (fun x=>w e s 1 7 3 5 8 rfl v x t o j)))
  (fun u=>w e s 1 3 5 8 4 rfl u t o n q)))
  (fun r=>w e s 0 4 1 8 5 rfl m q j o r)))
  (fun p=>w e s 1 6 2 5 8 rfl p g i o j)))))
  (fun l=>b e 4 6 (fun m=>b e 4 8 (fun n=>w e s 0 2 8 4 6 rfl z c n m f)
  (fun n=>b e 1 6 (fun o=>b e 1 5 (fun p=>b e 3 5 (fun q=>w e s 0 3 5 1 6 rfl a q p o f)
  (fun q=>b e 1 7 (fun r=>b e 3 7 (fun t=>w e s 0 3 7 1 6 rfl a t r o f)
  (fun t=>b e 5 7 (fun u=>b e 4 7 (fun v=>w e s 1 5 7 4 6 rfl p u v m o)
  (fun v=>w e s 2 4 7 3 5 rfl l v t q i))
  (fun u=>w e s 2 5 7 3 6 rfl i u t h g)))
  (fun r=>b e 2 7 (fun t=>b e 0 7 (fun u=>w e s 0 3 8 2 7 rfl a d c t u)
  (fun u=>b e 0 4 (fun v=>b e 0 5 (fun x=>w e s 0 4 6 1 5 rfl v m o p x)
  (fun x=>b e 1 3 (fun y=>w e s 0 3 1 6 4 rfl a y o m v)
  (fun y=>w e s 0 5 3 1 7 rfl x q y r u)))
  (fun v=>w e s 0 4 8 1 7 rfl v n j r u)))
  (fun t=>w e s 1 7 2 4 8 rfl r t l n j))))
  (fun p=>w e s 1 5 2 4 8 rfl p i l n j))
  (fun o=>w e s 1 6 2 4 8 rfl o g l n j)))
  (fun m=>b e 3 5 (fun n=>b e 5 8 (fun o=>w e s 0 2 8 5 3 rfl z c o n a)
  (fun o=>b e 1 6 (fun p=>b e 1 5 (fun q=>w e s 0 3 5 1 6 rfl a n q p f)
  (fun q=>b e 1 4 (fun r=>b e 1 3 (fun t=>b e 0 5 (fun u=>w e s 0 2 8 3 5 rfl z c d n u)
  (fun u=>b e 0 4 (fun v=>b e 1 7 (fun x=>b e 2 7 (fun y=>w e s 0 2 7 1 3 rfl z y x t a)
  (fun y=>b e 3 7 (fun A=>w e s 0 3 7 1 4 rfl a A x r v)
  (fun A=>w e s 2 4 6 3 7 rfl l m h A y)))
  (fun x=>b e 2 7 (fun y=>b e 5 7 (fun A=>w e s 0 2 7 5 3 rfl z y A n a)
  (fun A=>b e 3 7 (fun B=>b e 0 7 (fun C=>w e s 0 2 8 3 7 rfl z c d B C)
  (fun C=>w e s 0 5 8 1 7 rfl u o j x C))
  (fun B=>w e s 2 5 7 3 6 rfl i A B h g)))
  (fun y=>w e s 1 7 2 5 8 rfl x y i o j)))
  (fun v=>w e s 0 4 6 2 5 rfl v m g i u)))
  (fun t=>w e s 1 3 6 2 5 rfl t h g i q))
  (fun r=>w e s 1 4 2 5 8 rfl r l i o j)))
  (fun p=>w e s 1 6 2 5 8 rfl p g i o j)))
  (fun n=>w e s 2 4 6 3 5 rfl l m h n i))))))))
  (fun f=>b e 0 7 (fun g=>b e 2 7 (fun h=>w e s 0 3 8 2 7 rfl a d c h g)
  (fun h=>b e 3 7 (fun i=>w e s 0 2 8 3 7 rfl z c d i g)
  (fun i=>b e 4 7 (fun j=>b e 4 8 (fun l=>w e s 0 2 8 4 7 rfl z c l j g)
  (fun l=>b e 1 3 (fun m=>b e 1 4 (fun n=>w e s 0 3 1 4 7 rfl a m n j g)
  (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 3 rfl z c o m a)
  (fun o=>b e 5 8 (fun p=>b e 5 7 (fun q=>w e s 0 2 8 5 7 rfl z c p q g)
  (fun q=>b e 2 5 (fun r=>w e s 0 2 5 8 3 rfl z r p d a)
  (fun r=>b e 2 6 (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 3 rfl z t u m a)
  (fun u=>b e 0 4 (fun v=>b e 2 4 (fun x=>w e s 0 3 8 2 4 rfl a d c x v)
  (fun x=>b e 1 7 (fun y=>w e s 0 3 1 7 4 rfl a m y j v)
  (fun y=>w e s 1 4 2 5 7 rfl n x r q y)))
  (fun v=>w e s 0 4 8 1 6 rfl v l o u f)))
  (fun t=>b e 3 6 (fun u=>b e 6 8 (fun v=>w e s 0 2 8 6 3 rfl z c v u a)
  (fun v=>b e 1 7 (fun x=>b e 0 4 (fun y=>w e s 0 3 1 7 4 rfl a m x j y)
  (fun y=>w e s 0 4 1 8 6 rfl y n o v f))
  (fun x=>w e s 1 7 2 6 8 rfl x h t v o)))
  (fun u=>w e s 2 5 7 3 6 rfl r q i u t)))))
  (fun p=>b e 4 6 (fun q=>b e 3 6 (fun r=>w e s 0 3 6 4 7 rfl a r q j g)
  (fun r=>b e 2 6 (fun t=>w e s 0 2 6 4 7 rfl z t q j g)
  (fun t=>b e 5 7 (fun u=>b e 0 4 (fun v=>b e 6 8 (fun x=>w e s 0 2 8 6 4 rfl z c x q v)
  (fun x=>b e 1 7 (fun y=>w e s 0 3 1 7 4 rfl a m y j v)
  (fun y=>w e s 1 7 2 6 8 rfl y h t x o)))
  (fun v=>b e 0 5 (fun x=>b e 2 5 (fun y=>w e s 0 3 8 2 5 rfl a d c y x)
  (fun y=>b e 1 7 (fun A=>w e s 0 3 1 7 5 rfl a m A u x)
  (fun A=>w e s 1 7 2 5 8 rfl A h y p o)))
  (fun x=>w e s 0 4 1 8 5 rfl v n o p x)))
  (fun u=>b e 3 5 (fun v=>b e 0 5 (fun x=>w e s 0 2 8 3 5 rfl z c d v x)
  (fun x=>w e s 0 5 7 2 6 rfl x u h t f))
  (fun v=>w e s 2 6 3 5 7 rfl t r v u h)))))
  (fun q=>b e 0 5 (fun r=>b e 2 5 (fun t=>w e s 0 3 8 2 5 rfl a d c t r)
  (fun t=>b e 2 6 (fun u=>b e 1 7 (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 3 rfl z u x m a)
  (fun x=>b e 0 4 (fun y=>w e s 0 3 1 7 4 rfl a m v j y)
  (fun y=>w e s 0 4 8 1 6 rfl y l o x f)))
  (fun v=>w e s 1 7 2 5 8 rfl v h t p o))
  (fun u=>w e s 2 5 8 4 6 rfl t p l q u)))
  (fun r=>w e s 0 5 8 4 6 rfl r p l q f))))))
  (fun m=>b e 3 6 (fun n=>b e 4 6 (fun o=>w e s 0 3 6 4 7 rfl a n o j g)
  (fun o=>b e 6 8 (fun p=>w e s 0 2 8 6 3 rfl z c p n a)
  (fun p=>b e 5 8 (fun q=>b e 3 5 (fun r=>w e s 0 2 8 5 3 rfl z c q r a)
  (fun r=>b e 2 5 (fun t=>w e s 0 2 5 8 3 rfl z t q d a)
  (fun t=>b e 1 5 (fun u=>b e 1 6 (fun v=>w e s 1 5 8 3 6 rfl u q d n v)
  (fun v=>b e 2 6 (fun x=>b e 0 5 (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 5 rfl z c A u y)
  (fun A=>b e 1 4 (fun B=>w e s 0 5 1 4 7 rfl y u B j g)
  (fun B=>b e 2 4 (fun C=>b e 0 4 (fun D=>w e s 0 3 6 2 4 rfl a n x C D)
  (fun D=>w e s 0 4 1 8 6 rfl D B A p f))
  (fun C=>w e s 1 3 5 2 4 rfl m r t C B))))
  (fun y=>w e s 0 5 3 1 6 rfl y r m v f))
  (fun x=>w e s 1 3 5 2 6 rfl m r t x v)))
  (fun u=>w e s 1 3 7 2 5 rfl m i h t u))))
  (fun q=>b e 0 5 (fun r=>b e 2 5 (fun t=>w e s 0 3 8 2 5 rfl a d c t r)
  (fun t=>b e 2 6 (fun u=>b e 2 4 (fun v=>b e 1 5 (fun x=>b e 1 4 (fun y=>w e s 0 2 4 1 5 rfl z v y x r)
  (fun y=>b e 3 5 (fun A=>w e s 0 2 6 3 5 rfl z u n A r)
  (fun A=>w e s 1 3 5 8 4 rfl m A q l y)))
  (fun x=>w e s 1 3 7 2 5 rfl m i h t x))
  (fun v=>w e s 2 4 6 8 5 rfl v o p q t))
  (fun u=>w e s 2 5 8 4 6 rfl t q l o u)))
  (fun r=>w e s 0 5 8 4 6 rfl r q l o f)))))
  (fun n=>b e 5 8 (fun o=>b e 5 7 (fun p=>w e s 0 2 8 5 7 rfl z c o p g)
  (fun p=>b e 0 5 (fun q=>b e 2 5 (fun r=>w e s 0 2 5 8 3 rfl z r o d a)
  (fun r=>b e 2 6 (fun t=>b e 1 5 (fun u=>b e 1 4 (fun v=>w e s 0 5 1 4 7 rfl q u v j g)
  (fun v=>b e 6 8 (fun x=>w e s 0 2 6 8 3 rfl z t x d a)
  (fun x=>w e s 1 3 6 8 4 rfl m n x l v)))
  (fun u=>w e s 1 3 7 2 5 rfl m i h r u))
  (fun t=>w e s 2 5 7 3 6 rfl r p i n t)))
  (fun q=>w e s 0 5 7 3 6 rfl q p i n f)))
  (fun o=>b e 1 8 (fun p=>b e 1 7 (fun q=>w e s 0 2 8 1 7 rfl z c p q g)
  (fun q=>b e 2 6 (fun r=>b e 6 8 (fun t=>w e s 0 2 6 8 3 rfl z r t d a)
  (fun t=>b e 1 5 (fun u=>b e 1 4 (fun v=>b e 4 6 (fun x=>w e s 0 2 6 4 7 rfl z r x j g)
  (fun x=>b e 2 4 (fun y=>b e 0 5 (fun A=>w e s 0 2 4 1 5 rfl z y v u A)
  (fun A=>w e s 0 5 8 4 6 rfl A o l x f))
  (fun y=>w e s 2 4 6 3 7 rfl y x n i h)))
  (fun v=>w e s 1 3 6 8 4 rfl m n t l v))
  (fun u=>w e s 1 3 6 8 5 rfl m n t o u)))
  (fun r=>w e s 1 3 6 2 7 rfl m n r h q)))
  (fun p=>b e 5 7 (fun q=>b e 4 6 (fun r=>b e 2 6 (fun t=>w e s 0 2 6 4 7 rfl z t r j g)
  (fun t=>b e 1 6 (fun u=>b e 1 5 (fun v=>w e s 1 5 7 4 6 rfl v q j r u)
  (fun v=>b e 2 5 (fun x=>b e 0 5 (fun y=>w e s 0 3 8 2 5 rfl a d c x y)
  (fun y=>w e s 0 5 1 3 6 rfl y v m n f))
  (fun x=>w e s 1 3 6 2 5 rfl m n t x v)))
  (fun u=>w e s 1 3 7 2 6 rfl m i h t u)))
  (fun r=>w e s 1 3 6 4 8 rfl m n r l p))
  (fun q=>w e s 1 3 7 5 8 rfl m i q o p)))))))
  (fun j=>b e 3 6 (fun l=>b e 6 8 (fun m=>w e s 0 2 8 6 3 rfl z c m l a)
  (fun m=>b e 5 8 (fun n=>b e 5 7 (fun o=>w e s 0 2 8 5 7 rfl z c n o g)
  (fun o=>b e 3 5 (fun p=>w e s 0 2 8 5 3 rfl z c n p a)
  (fun p=>b e 2 5 (fun q=>w e s 0 2 5 8 3 rfl z q n d a)
  (fun q=>b e 2 4 (fun r=>b e 4 6 (fun t=>w e s 0 2 4 6 3 rfl z r t l a)
  (fun t=>b e 2 6 (fun u=>b e 0 5 (fun v=>b e 0 4 (fun x=>w e s 0 3 6 2 4 rfl a l u r x)
  (fun x=>b e 1 3 (fun y=>b e 1 4 (fun A=>w e s 0 2 4 1 3 rfl z r A y a)
  (fun A=>b e 1 8 (fun B=>w e s 0 2 8 1 3 rfl z c B y a)
  (fun B=>w e s 0 4 1 8 6 rfl x A B m f)))
  (fun y=>b e 1 6 (fun A=>b e 1 5 (fun B=>w e s 0 2 6 1 5 rfl z u A B v)
  (fun B=>w e s 1 3 7 2 5 rfl y i h q B))
  (fun A=>w e s 1 3 7 4 6 rfl y i j t A))))
  (fun v=>w e s 0 5 7 4 6 rfl v o j t f))
  (fun u=>w e s 2 5 7 4 6 rfl q o j t u)))
  (fun r=>w e s 2 4 7 3 5 rfl r j i p q)))))
  (fun n=>b e 1 8 (fun o=>b e 1 7 (fun p=>w e s 0 2 8 1 7 rfl z c o p g)
  (fun p=>b e 1 3 (fun q=>w e s 0 2 8 1 3 rfl z c o q a)
  (fun q=>b e 1 4 (fun r=>b e 4 6 (fun t=>w e s 1 4 6 3 8 rfl r t l d o)
  (fun t=>b e 1 6 (fun u=>b e 4 8 (fun v=>w e s 1 4 8 3 6 rfl r v d l u)
  (fun v=>b e 2 6 (fun x=>b e 1 5 (fun y=>b e 0 5 (fun A=>w e s 0 2 6 1 5 rfl z x u y A)
  (fun A=>w e s 0 5 8 4 6 rfl A n v t f))
  (fun y=>w e s 1 5 8 4 7 rfl y n v j p))
  (fun x=>w e s 2 6 8 4 7 rfl x m v j h)))
  (fun u=>w e s 1 3 7 4 6 rfl q i j t u)))
  (fun r=>b e 2 4 (fun t=>b e 4 6 (fun u=>w e s 0 2 4 6 3 rfl z t u l a)
  (fun u=>b e 1 5 (fun v=>b e 2 6 (fun x=>b e 4 8 (fun y=>w e s 0 2 4 8 3 rfl z t y d a)
  (fun y=>b e 1 6 (fun A=>b e 0 5 (fun B=>w e s 0 2 6 1 5 rfl z x A v B)
  (fun B=>w e s 0 5 8 4 6 rfl B n y u f))
  (fun A=>w e s 1 3 7 4 6 rfl q i j u A)))
  (fun x=>w e s 1 4 6 2 7 rfl r u x h p))
  (fun v=>w e s 1 4 6 8 5 rfl r u m n v)))
  (fun t=>w e s 1 3 7 2 4 rfl q i h t r)))))
  (fun o=>b e 2 4 (fun p=>b e 4 6 (fun q=>w e s 0 2 4 6 3 rfl z p q l a)
  (fun q=>b e 1 7 (fun r=>b e 0 4 (fun t=>w e s 0 3 8 2 4 rfl a d c p t)
  (fun t=>b e 2 6 (fun u=>b e 4 8 (fun v=>w e s 0 2 4 8 3 rfl z p v d a)
  (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 7 rfl z u x r g)
  (fun x=>w e s 0 4 8 1 6 rfl t v o x f)))
  (fun u=>w e s 0 4 7 2 6 rfl t j h u f)))
  (fun r=>w e s 1 7 4 6 8 rfl r j q m o)))
  (fun p=>b e 2 5 (fun q=>b e 0 5 (fun r=>w e s 0 3 8 2 5 rfl a d c q r)
  (fun r=>b e 1 5 (fun t=>b e 1 3 (fun u=>w e s 0 2 5 1 3 rfl z q t u a)
  (fun u=>b e 4 8 (fun v=>b e 1 4 (fun x=>w e s 1 4 8 2 5 rfl x v c q t)
  (fun x=>w e s 1 3 7 2 4 rfl u i h p x))
  (fun v=>w e s 1 3 7 4 8 rfl u i j v o)))
  (fun t=>w e s 0 5 1 8 6 rfl r t o m f)))
  (fun q=>b e 3 5 (fun r=>b e 1 7 (fun t=>b e 1 6 (fun u=>w e s 0 3 6 1 7 rfl a l u t g)
  (fun u=>b e 2 6 (fun v=>b e 1 5 (fun x=>w e s 0 3 5 1 7 rfl a r x t g)
  (fun x=>b e 0 5 (fun y=>w e s 0 2 6 3 5 rfl z v l r y)
  (fun y=>w e s 0 5 1 8 6 rfl y x o m f)))
  (fun v=>w e s 1 6 2 5 8 rfl u v q n o)))
  (fun t=>w e s 1 7 2 5 8 rfl t h q n o))
  (fun r=>w e s 2 4 7 3 5 rfl p j i r q)))))))
  (fun l=>b e 0 4 (fun m=>b e 2 4 (fun n=>w e s 0 3 8 2 4 rfl a d c n m)
  (fun n=>b e 2 6 (fun o=>b e 6 8 (fun p=>w e s 0 2 6 8 3 rfl z o p d a)
  (fun p=>b e 1 8 (fun q=>b e 1 4 (fun r=>w e s 0 2 8 1 4 rfl z c q r m)
  (fun r=>b e 1 6 (fun t=>b e 1 3 (fun u=>w e s 0 2 6 1 3 rfl z o t u a)
  (fun u=>w e s 1 3 7 2 4 rfl u i h n r))
  (fun t=>w e s 1 4 7 3 6 rfl r j i l t)))
  (fun q=>b e 1 7 (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 7 rfl z o t r g)
  (fun t=>b e 1 4 (fun u=>b e 5 8 (fun v=>b e 2 5 (fun x=>w e s 0 2 5 8 3 rfl z x v d a)
  (fun x=>b e 3 5 (fun y=>w e s 0 2 8 5 3 rfl z c v y a)
  (fun y=>w e s 2 4 7 3 5 rfl n j i y x)))
  (fun v=>b e 3 5 (fun x=>b e 1 5 (fun y=>w e s 0 3 5 1 4 rfl a x y u m)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 8 3 5 rfl z c d x A)
  (fun A=>w e s 0 5 1 8 6 rfl A y q p f)))
  (fun x=>w e s 1 6 3 5 8 rfl t l x v q)))
  (fun u=>w e s 1 4 7 3 6 rfl u j i l t)))
  (fun r=>w e s 1 7 3 6 8 rfl r i l p q))))
  (fun o=>w e s 2 4 7 3 6 rfl n j i l o)))
  (fun m=>w e s 0 4 7 3 6 rfl m j i l f))))))
  (fun g=>b e 0 4 (fun h=>b e 2 4 (fun i=>w e s 0 3 8 2 4 rfl a d c i h)
  (fun i=>b e 2 5 (fun j=>b e 0 5 (fun l=>w e s 0 3 8 2 5 rfl a d c j l)
  (fun l=>b e 5 8 (fun m=>w e s 0 2 5 8 3 rfl z j m d a)
  (fun m=>b e 1 3 (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 3 rfl z c o n a)
  (fun o=>b e 1 7 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 1 3 rfl z q p n a)
  (fun q=>b e 4 6 (fun r=>b e 1 6 (fun t=>w e s 0 3 1 6 4 rfl a n t r h)
  (fun t=>w e s 0 5 8 1 6 rfl l m o t f))
  (fun r=>w e s 0 6 4 2 7 rfl f r i q g)))
  (fun p=>w e s 0 5 8 1 7 rfl l m o p g)))
  (fun n=>b e 5 7 (fun o=>b e 3 7 (fun p=>w e s 0 2 5 7 3 rfl z j o p a)
  (fun p=>b e 1 6 (fun q=>b e 1 5 (fun r=>b e 4 7 (fun t=>w e s 0 2 5 7 4 rfl z j o t h)
  (fun t=>b e 1 4 (fun u=>w e s 0 2 5 1 4 rfl z j r u h)
  (fun u=>b e 2 7 (fun v=>b e 2 6 (fun x=>w e s 1 5 7 2 6 rfl r o v x q)
  (fun x=>w e s 0 6 2 4 7 rfl f x i t g))
  (fun v=>w e s 1 3 7 2 4 rfl n p v i u))))
  (fun r=>w e s 0 5 1 3 7 rfl l r n p g))
  (fun q=>w e s 0 6 1 3 7 rfl f q n p g)))
  (fun o=>b e 6 8 (fun p=>b e 4 6 (fun q=>w e s 0 2 8 6 4 rfl z c p q h)
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>w e s 0 2 6 8 3 rfl z t p d a)
  (fun t=>b e 3 6 (fun u=>w e s 0 2 8 6 3 rfl z c p u a)
  (fun u=>b e 1 4 (fun v=>b e 1 7 (fun x=>w e s 0 2 7 1 4 rfl z r x v h)
  (fun x=>w e s 0 6 3 1 7 rfl f u n x g))
  (fun v=>w e s 1 3 6 2 4 rfl n u t i v))))
  (fun r=>w e s 0 6 4 2 7 rfl f q i r g)))
  (fun p=>w e s 0 6 8 5 7 rfl f p m o g))))))
  (fun j=>b e 1 4 (fun l=>b e 1 8 (fun m=>w e s 0 2 8 1 4 rfl z c m l h)
  (fun m=>b e 1 7 (fun n=>b e 3 7 (fun o=>w e s 0 3 7 1 4 rfl a o n l h)
  (fun o=>b e 2 7 (fun p=>w e s 0 2 7 1 4 rfl z p n l h)
  (fun p=>b e 4 6 (fun q=>b e 6 8 (fun r=>w e s 0 2 8 6 4 rfl z c r q h)
  (fun r=>b e 1 6 (fun t=>b e 3 6 (fun u=>w e s 0 3 6 1 4 rfl a u t l h)
  (fun u=>b e 1 3 (fun v=>w e s 0 3 1 6 4 rfl a v t q h)
  (fun v=>b e 1 5 (fun x=>b e 0 5 (fun y=>w e s 0 4 6 1 5 rfl h q t x y)
  (fun y=>b e 5 7 (fun A=>b e 4 7 (fun B=>w e s 1 5 7 4 6 rfl x A B q t)
  (fun B=>w e s 0 5 2 4 7 rfl y j i B g))
  (fun A=>w e s 0 5 7 3 6 rfl y A o u f)))
  (fun x=>w e s 1 3 7 2 5 rfl v o p j x))))
  (fun t=>b e 1 3 (fun u=>b e 4 7 (fun v=>w e s 0 3 1 7 4 rfl a u n v h)
  (fun v=>b e 3 5 (fun x=>b e 1 5 (fun y=>w e s 0 3 5 1 4 rfl a x y l h)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 8 3 5 rfl z c d x A)
  (fun A=>w e s 0 5 1 8 6 rfl A y m r f)))
  (fun x=>w e s 2 4 7 3 5 rfl i v o x j)))
  (fun u=>w e s 0 6 1 3 7 rfl f t u o g))))
  (fun q=>w e s 0 6 4 2 7 rfl f q i p g))))
  (fun n=>b e 6 8 (fun o=>b e 4 6 (fun p=>w e s 0 2 8 6 4 rfl z c o p h)
  (fun p=>b e 0 5 (fun q=>b e 3 6 (fun r=>w e s 0 2 8 6 3 rfl z c o r a)
  (fun r=>b e 3 5 (fun t=>w e s 0 2 8 3 5 rfl z c d t q)
  (fun t=>w e s 2 4 6 3 5 rfl i p r t j)))
  (fun q=>w e s 0 5 2 4 6 rfl q j i p f)))
  (fun o=>w e s 0 6 8 1 7 rfl f o m n g))))
  (fun l=>b e 1 3 (fun m=>b e 1 8 (fun n=>w e s 0 2 8 1 3 rfl z c n m a)
  (fun n=>b e 5 8 (fun o=>b e 3 5 (fun p=>w e s 0 2 8 5 3 rfl z c o p a)
  (fun p=>b e 1 7 (fun q=>b e 5 7 (fun r=>w e s 1 3 8 5 7 rfl m d o r q)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 1 3 rfl z t q m a)
  (fun t=>b e 1 5 (fun u=>b e 3 7 (fun v=>w e s 1 5 8 3 7 rfl u o d v q)
  (fun v=>b e 4 7 (fun x=>w e s 0 3 1 7 4 rfl a m q x h)
  (fun x=>w e s 2 4 7 3 5 rfl i x v p j)))
  (fun u=>w e s 1 4 2 7 5 rfl l i t r u))))
  (fun q=>b e 6 8 (fun r=>b e 4 6 (fun t=>w e s 0 2 8 6 4 rfl z c r t h)
  (fun t=>w e s 0 6 4 1 7 rfl f t l q g))
  (fun r=>w e s 0 6 8 1 7 rfl f r n q g))))
  (fun o=>w e s 1 4 2 5 8 rfl l i j o n)))
  (fun m=>b e 3 5 (fun n=>b e 5 8 (fun o=>w e s 0 2 8 5 3 rfl z c o n a)
  (fun o=>b e 0 5 (fun p=>w e s 0 2 8 3 5 rfl z c d n p)
  (fun p=>b e 4 7 (fun q=>b e 4 6 (fun r=>b e 6 8 (fun t=>w e s 0 2 8 6 4 rfl z c t r h)
  (fun t=>b e 5 7 (fun u=>w e s 0 3 5 7 4 rfl a n u q h)
  (fun u=>w e s 0 6 8 5 7 rfl f t o u g)))
  (fun r=>w e s 0 5 2 4 6 rfl p j i r f))
  (fun q=>w e s 0 5 2 4 7 rfl p j i q g))))
  (fun n=>w e s 1 3 5 2 4 rfl m n j i l))))))
  (fun h=>b e 0 5 (fun i=>b e 2 5 (fun j=>w e s 0 3 8 2 5 rfl a d c j i)
  (fun j=>b e 3 5 (fun l=>w e s 0 2 8 3 5 rfl z c d l i)
  (fun l=>b e 2 4 (fun m=>b e 4 8 (fun n=>w e s 0 2 4 8 3 rfl z m n d a)
  (fun n=>b e 1 3 (fun o=>b e 1 8 (fun p=>w e s 0 2 8 1 3 rfl z c p o a)
  (fun p=>b e 1 7 (fun q=>b e 1 6 (fun r=>b e 2 6 (fun t=>w e s 0 2 6 1 3 rfl z t r o a)
  (fun t=>b e 5 7 (fun u=>w e s 0 3 1 7 5 rfl a o q u i)
  (fun u=>w e s 0 6 2 5 7 rfl f t j u g)))
  (fun r=>w e s 0 4 8 1 6 rfl h n p r f))
  (fun q=>w e s 0 4 8 1 7 rfl h n p q g)))
  (fun o=>b e 3 6 (fun p=>b e 6 8 (fun q=>w e s 0 2 8 6 3 rfl z c q p a)
  (fun q=>b e 4 7 (fun r=>b e 3 7 (fun t=>w e s 0 2 4 7 3 rfl z m r t a)
  (fun t=>b e 1 6 (fun u=>b e 1 4 (fun v=>b e 1 5 (fun x=>w e s 0 2 4 1 5 rfl z m v x i)
  (fun x=>b e 2 7 (fun y=>b e 1 8 (fun A=>w e s 1 4 7 2 8 rfl v r y c A)
  (fun A=>b e 2 6 (fun B=>w e s 1 4 7 2 6 rfl v r y B u)
  (fun B=>w e s 1 5 2 6 8 rfl x j B q A)))
  (fun y=>w e s 1 3 7 2 5 rfl o t y j x)))
  (fun v=>w e s 0 4 1 3 7 rfl h v o t g))
  (fun u=>w e s 0 6 1 3 7 rfl f u o t g)))
  (fun r=>w e s 0 6 8 4 7 rfl f q n r g)))
  (fun p=>b e 5 7 (fun q=>b e 1 4 (fun r=>b e 4 7 (fun t=>w e s 0 2 4 7 5 rfl z m t q i)
  (fun t=>b e 6 8 (fun u=>b e 1 6 (fun v=>w e s 1 4 2 8 6 rfl r m c u v)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 8 3 rfl z x u d a)
  (fun x=>w e s 1 3 5 2 6 rfl o l j x v)))
  (fun u=>w e s 0 6 8 4 7 rfl f u n t g)))
  (fun r=>w e s 0 4 1 3 6 rfl h r o p f))
  (fun q=>w e s 0 6 3 5 7 rfl f p l q g)))))
  (fun m=>b e 5 7 (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>w e s 0 3 1 7 5 rfl a o p n i)
  (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 3 rfl z c q o a)
  (fun q=>b e 6 8 (fun r=>b e 4 8 (fun t=>b e 3 6 (fun u=>w e s 0 2 8 6 3 rfl z c r u a)
  (fun u=>b e 4 6 (fun v=>b e 1 4 (fun x=>w e s 1 3 8 6 4 rfl o d r v x)
  (fun x=>b e 5 8 (fun y=>b e 4 7 (fun A=>w e s 4 6 8 5 7 rfl v r y n A)
  (fun A=>b e 1 6 (fun B=>w e s 1 3 8 4 6 rfl o d t v B)
  (fun B=>w e s 0 4 7 1 6 rfl h A p B f)))
  (fun y=>w e s 1 4 2 5 8 rfl x m j y q)))
  (fun v=>w e s 2 4 6 3 5 rfl m v u l j)))
  (fun t=>w e s 0 4 8 1 7 rfl h t q p g))
  (fun r=>w e s 0 6 8 1 7 rfl f r q p g))))
  (fun o=>b e 1 4 (fun p=>b e 1 7 (fun q=>b e 1 5 (fun r=>b e 3 7 (fun t=>w e s 0 3 7 1 5 rfl a t q r i)
  (fun t=>b e 4 7 (fun u=>b e 1 6 (fun v=>b e 4 6 (fun x=>w e s 1 5 7 4 6 rfl r n u x v)
  (fun x=>b e 3 6 (fun y=>w e s 0 3 6 1 5 rfl a y v r i)
  (fun y=>w e s 0 4 6 3 7 rfl h x y t g)))
  (fun v=>w e s 0 6 1 3 7 rfl f v o t g))
  (fun u=>w e s 2 4 7 3 5 rfl m u t l j)))
  (fun r=>b e 6 8 (fun t=>b e 3 6 (fun u=>w e s 0 2 8 6 3 rfl z c t u a)
  (fun u=>b e 2 6 (fun v=>w e s 0 2 6 8 3 rfl z v t d a)
  (fun v=>w e s 1 3 6 2 5 rfl o u v j r)))
  (fun t=>b e 4 8 (fun u=>b e 3 7 (fun v=>w e s 1 4 8 3 7 rfl p u d v q)
  (fun v=>b e 2 7 (fun x=>w e s 1 4 8 2 7 rfl p u c x q)
  (fun x=>w e s 1 3 7 2 5 rfl o v x j r)))
  (fun u=>b e 1 8 (fun v=>b e 4 7 (fun x=>b e 3 7 (fun y=>w e s 1 4 7 3 8 rfl p x y d v)
  (fun y=>b e 2 7 (fun A=>w e s 1 4 7 2 8 rfl p x A c v)
  (fun A=>w e s 1 3 7 2 5 rfl o y A j r)))
  (fun x=>w e s 0 6 8 4 7 rfl f t u x g))
  (fun v=>w e s 1 5 2 4 8 rfl r j m u v)))))
  (fun q=>b e 2 7 (fun r=>b e 3 6 (fun t=>b e 6 8 (fun u=>w e s 0 2 8 6 3 rfl z c u t a)
  (fun u=>b e 1 8 (fun v=>b e 1 5 (fun x=>w e s 0 2 8 1 5 rfl z c v x i)
  (fun x=>b e 4 7 (fun y=>w e s 1 4 7 2 8 rfl p y r c v)
  (fun y=>w e s 1 5 2 4 7 rfl x j m y q)))
  (fun v=>w e s 0 6 8 1 7 rfl f u v q g)))
  (fun t=>w e s 0 6 3 1 7 rfl f t o q g))
  (fun r=>w e s 1 3 5 2 7 rfl o l j r q)))
  (fun p=>w e s 1 3 5 2 4 rfl o l j m p)))
  (fun n=>w e s 0 4 2 5 7 rfl h m j n g)))))
  (fun i=>b e 1 3 (fun j=>b e 1 8 (fun l=>w e s 0 2 8 1 3 rfl z c l j a)
  (fun l=>b e 5 8 (fun m=>b e 3 5 (fun n=>w e s 0 2 8 5 3 rfl z c m n a)
  (fun n=>b e 2 5 (fun o=>w e s 0 2 5 8 3 rfl z o m d a)
  (fun o=>b e 2 4 (fun p=>b e 1 4 (fun q=>w e s 0 2 4 1 3 rfl z p q j a)
  (fun q=>b e 6 8 (fun r=>b e 3 6 (fun t=>w e s 0 2 8 6 3 rfl z c r t a)
  (fun t=>b e 5 7 (fun u=>b e 1 7 (fun v=>w e s 1 3 8 5 7 rfl j d m u v)
  (fun v=>b e 4 8 (fun x=>w e s 0 2 4 8 3 rfl z p x d a)
  (fun x=>w e s 0 4 8 1 7 rfl h x l v g)))
  (fun u=>w e s 0 6 3 5 7 rfl f t n u g)))
  (fun r=>w e s 0 4 1 8 6 rfl h q l r f)))
  (fun p=>b e 4 7 (fun q=>b e 4 6 (fun r=>b e 5 7 (fun t=>b e 6 8 (fun u=>w e s 4 6 8 5 7 rfl r u m t q)
  (fun u=>b e 1 7 (fun v=>w e s 1 3 8 5 7 rfl j d m t v)
  (fun v=>w e s 0 6 8 1 7 rfl f u l v g)))
  (fun t=>w e s 0 4 2 5 7 rfl h p o t g))
  (fun r=>w e s 0 5 2 4 6 rfl i o p r f))
  (fun q=>w e s 0 5 2 4 7 rfl i o p q g)))))
  (fun m=>b e 1 7 (fun n=>b e 2 7 (fun o=>w e s 0 2 7 1 3 rfl z o n j a)
  (fun o=>b e 1 6 (fun p=>b e 2 6 (fun q=>w e s 0 2 6 1 3 rfl z q p j a)
  (fun q=>b e 5 7 (fun r=>b e 4 7 (fun t=>b e 4 8 (fun u=>w e s 1 3 8 4 7 rfl j d u t n)
  (fun u=>b e 4 6 (fun v=>b e 1 5 (fun x=>w e s 1 5 7 4 6 rfl x r t v p)
  (fun x=>w e s 0 4 8 1 5 rfl h u l x i))
  (fun v=>w e s 0 4 6 2 7 rfl h v q o g)))
  (fun t=>w e s 0 4 7 2 6 rfl h t o q f))
  (fun r=>w e s 0 5 7 2 6 rfl i r o q f)))
  (fun p=>w e s 0 5 8 1 6 rfl i m l p f)))
  (fun n=>w e s 0 5 8 1 7 rfl i m l n g))))
  (fun j=>b e 1 4 (fun l=>b e 4 7 (fun m=>b e 3 7 (fun n=>b e 1 8 (fun o=>w e s 1 4 7 3 8 rfl l m n d o)
  (fun o=>b e 4 8 (fun p=>b e 1 7 (fun q=>w e s 1 4 8 3 7 rfl l p d n q)
  (fun q=>b e 6 8 (fun r=>b e 3 6 (fun t=>w e s 0 2 8 6 3 rfl z c r t a)
  (fun t=>w e s 0 6 3 1 7 rfl f t j q g))
  (fun r=>w e s 0 6 8 1 7 rfl f r o q g)))
  (fun p=>b e 1 7 (fun q=>b e 1 6 (fun r=>b e 3 6 (fun t=>w e s 1 4 7 3 6 rfl l m n t r)
  (fun t=>b e 4 6 (fun u=>b e 1 5 (fun v=>b e 5 8 (fun x=>w e s 1 5 8 3 7 rfl v x d n q)
  (fun x=>b e 5 7 (fun y=>w e s 1 5 7 4 6 rfl v y m u r)
  (fun y=>w e s 0 4 8 5 7 rfl h p x y g)))
  (fun v=>w e s 0 4 8 1 5 rfl h p o v i))
  (fun u=>w e s 1 3 6 4 8 rfl j t u p o)))
  (fun r=>w e s 0 4 8 1 6 rfl h p o r f))
  (fun q=>w e s 0 4 8 1 7 rfl h p o q g))))
  (fun n=>b e 1 6 (fun o=>b e 1 5 (fun p=>b e 5 8 (fun q=>b e 3 6 (fun r=>w e s 1 5 8 3 6 rfl p q d r o)
  (fun r=>b e 2 6 (fun t=>w e s 1 5 8 2 6 rfl p q c t o)
  (fun t=>b e 2 4 (fun u=>w e s 1 4 2 8 5 rfl l u c q p)
  (fun u=>b e 1 7 (fun v=>b e 2 7 (fun x=>w e s 1 5 8 2 7 rfl p q c x v)
  (fun x=>b e 4 6 (fun y=>b e 5 7 (fun A=>w e s 1 5 7 4 6 rfl p A m y o)
  (fun A=>w e s 0 4 2 7 5 rfl h u x A i))
  (fun y=>w e s 0 4 6 2 7 rfl h y t x g)))
  (fun v=>w e s 0 6 3 1 7 rfl f r j v g)))))
  (fun q=>b e 5 7 (fun r=>b e 4 6 (fun t=>w e s 1 5 7 4 6 rfl p r m t o)
  (fun t=>b e 4 8 (fun u=>b e 3 5 (fun v=>w e s 1 4 8 3 5 rfl l u d v p)
  (fun v=>b e 1 7 (fun x=>b e 6 8 (fun y=>w e s 1 6 8 4 7 rfl o y u m x)
  (fun y=>w e s 0 4 6 8 5 rfl h t y q i))
  (fun x=>w e s 0 5 3 1 7 rfl i v j x g)))
  (fun u=>w e s 0 5 8 4 6 rfl i q u t f)))
  (fun r=>b e 6 8 (fun t=>b e 2 5 (fun u=>w e s 1 5 2 8 6 rfl p u c t o)
  (fun u=>b e 2 4 (fun v=>w e s 1 4 2 8 6 rfl l v c t o)
  (fun v=>w e s 0 4 2 5 7 rfl h v u r g)))
  (fun t=>w e s 0 6 8 5 7 rfl f t q r g))))
  (fun p=>w e s 0 5 1 3 7 rfl i p j n g))
  (fun o=>w e s 0 6 1 3 7 rfl f o j n g)))
  (fun m=>b e 3 6 (fun n=>b e 6 8 (fun o=>w e s 0 2 8 6 3 rfl z c o n a)
  (fun o=>b e 4 8 (fun p=>b e 1 6 (fun q=>w e s 1 4 8 3 6 rfl l p d n q)
  (fun q=>b e 3 7 (fun r=>b e 1 7 (fun t=>w e s 1 4 8 3 7 rfl l p d r t)
  (fun t=>w e s 0 4 7 1 6 rfl h m t q f))
  (fun r=>w e s 0 6 1 3 7 rfl f q j r g)))
  (fun p=>w e s 0 6 8 4 7 rfl f o p m g)))
  (fun n=>b e 1 7 (fun o=>b e 1 5 (fun p=>b e 3 7 (fun q=>b e 5 8 (fun r=>w e s 1 5 8 3 7 rfl p r d q o)
  (fun r=>b e 4 8 (fun t=>w e s 1 4 8 3 7 rfl l t d q o)
  (fun t=>w e s 0 5 8 4 7 rfl i r t m g)))
  (fun q=>w e s 0 4 7 3 6 rfl h m q n f))
  (fun p=>w e s 0 5 1 3 6 rfl i p j n f))
  (fun o=>w e s 0 6 3 1 7 rfl f n j o g))))
  (fun l=>b e 3 7 (fun m=>b e 3 6 (fun n=>b e 3 5 (fun o=>b e 6 8 (fun p=>w e s 0 2 8 6 3 rfl z c p n a)
  (fun p=>b e 1 8 (fun q=>b e 5 8 (fun r=>w e s 0 2 8 5 3 rfl z c r o a)
  (fun r=>b e 5 7 (fun t=>b e 1 7 (fun u=>w e s 1 7 5 3 8 rfl u t o d q)
  (fun u=>b e 1 5 (fun v=>w e s 1 5 7 3 8 rfl v t m d q)
  (fun v=>b e 4 7 (fun x=>b e 4 6 (fun y=>w e s 3 5 7 4 6 rfl o t x y n)
  (fun y=>w e s 0 4 6 8 5 rfl h y p r i))
  (fun x=>w e s 0 4 7 1 5 rfl h x u v i))))
  (fun t=>w e s 0 6 8 5 7 rfl f p r t g)))
  (fun q=>w e s 0 4 1 8 6 rfl h l q p f)))
  (fun o=>w e s 0 4 1 3 5 rfl h l j o i))
  (fun n=>w e s 0 4 1 3 6 rfl h l j n f))
  (fun m=>w e s 0 4 1 3 7 rfl h l j m g))))))))
  (fun d=>b e 3 6 (fun f=>b e 6 8 (fun g=>w e s 0 2 8 6 3 rfl z c g f a)
  (fun g=>b e 3 5 (fun h=>b e 5 8 (fun i=>w e s 0 2 8 5 3 rfl z c i h a)
  (fun i=>b e 3 7 (fun j=>b e 2 5 (fun l=>b e 5 7 (fun m=>w e s 0 2 5 7 3 rfl z l m j a)
  (fun m=>b e 0 7 (fun n=>w e s 0 2 5 3 7 rfl z l h j n)
  (fun n=>b e 0 6 (fun o=>w e s 0 2 5 3 6 rfl z l h f o)
  (fun o=>w e s 0 6 8 5 7 rfl o g i m n))))
  (fun l=>b e 4 6 (fun m=>b e 2 4 (fun n=>w e s 0 2 4 6 3 rfl z n m f a)
  (fun n=>b e 4 7 (fun o=>b e 5 7 (fun p=>w e s 3 5 7 4 6 rfl h p o m f)
  (fun p=>b e 0 6 (fun q=>w e s 0 3 7 4 6 rfl a j o m q)
  (fun q=>b e 0 7 (fun r=>w e s 0 3 6 4 7 rfl a f m o r)
  (fun r=>w e s 0 6 8 5 7 rfl q g i p r))))
  (fun o=>b e 1 7 (fun p=>b e 1 4 (fun q=>w e s 1 4 6 3 7 rfl q m f j p)
  (fun q=>b e 1 8 (fun r=>b e 0 7 (fun t=>w e s 0 2 8 1 7 rfl z c r p t)
  (fun t=>b e 0 5 (fun u=>b e 0 4 (fun v=>w e s 0 4 6 3 5 rfl v m f h u)
  (fun v=>b e 5 7 (fun x=>b e 1 6 (fun y=>w e s 1 6 3 5 7 rfl y f h x p)
  (fun y=>b e 0 6 (fun A=>w e s 0 5 7 3 6 rfl u x j f A)
  (fun A=>w e s 0 6 1 4 7 rfl A y q o t)))
  (fun x=>w e s 0 4 2 5 7 rfl v n l x t)))
  (fun u=>w e s 0 5 2 4 7 rfl u l n o t)))
  (fun r=>w e s 1 4 2 5 8 rfl q n l i r)))
  (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>w e s 1 4 6 3 5 rfl r m f h q)
  (fun r=>b e 5 7 (fun t=>b e 1 6 (fun u=>w e s 1 5 7 3 6 rfl q t j f u)
  (fun u=>b e 4 8 (fun v=>b e 2 6 (fun x=>b e 0 6 (fun y=>w e s 0 2 8 4 6 rfl z c v m y)
  (fun y=>b e 0 7 (fun A=>w e s 0 2 6 3 7 rfl z x f j A)
  (fun A=>w e s 0 6 1 4 7 rfl y u r o A)))
  (fun x=>w e s 1 6 2 4 7 rfl u x n o p))
  (fun v=>w e s 1 6 8 4 7 rfl u g v o p)))
  (fun t=>w e s 1 4 2 5 7 rfl r n l t p)))
  (fun q=>w e s 1 5 2 4 7 rfl q l n o p)))))
  (fun m=>b e 2 4 (fun n=>b e 4 7 (fun o=>w e s 0 2 4 7 3 rfl z n o j a)
  (fun o=>b e 5 7 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 5 3 rfl z q p h a)
  (fun q=>b e 1 4 (fun r=>b e 0 4 (fun t=>b e 1 7 (fun u=>w e s 0 3 7 1 4 rfl a j u r t)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 4 rfl z c v r t)
  (fun v=>w e s 1 7 2 5 8 rfl u q l i v)))
  (fun t=>b e 0 5 (fun u=>b e 0 6 (fun v=>w e s 0 5 7 3 6 rfl u p j f v)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 3 5 rfl z x f h u)
  (fun x=>w e s 0 4 7 2 6 rfl t o q x v)))
  (fun u=>w e s 0 4 6 8 5 rfl t m g i u)))
  (fun r=>b e 1 5 (fun t=>b e 1 6 (fun u=>w e s 1 5 7 3 6 rfl t p j f u)
  (fun u=>b e 2 6 (fun v=>b e 1 3 (fun x=>b e 1 8 (fun y=>w e s 0 2 8 1 3 rfl z c y x a)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 6 3 5 rfl z v f h A)
  (fun A=>b e 0 4 (fun B=>w e s 0 3 6 2 4 rfl a f v n B)
  (fun B=>w e s 0 4 1 8 5 rfl B r y i A))))
  (fun x=>w e s 1 3 8 6 4 rfl x d g m r))
  (fun v=>w e s 1 4 7 2 6 rfl r o q v u)))
  (fun t=>w e s 1 4 6 8 5 rfl r m g i t))))
  (fun p=>w e s 4 6 8 5 7 rfl m g i p o)))
  (fun n=>w e s 2 4 6 8 5 rfl n m g i l))))
  (fun j=>b e 1 7 (fun l=>b e 0 7 (fun m=>b e 1 6 (fun n=>w e s 0 3 6 1 7 rfl a f n l m)
  (fun n=>b e 1 5 (fun o=>w e s 0 3 5 1 7 rfl a h o l m)
  (fun o=>b e 1 8 (fun p=>w e s 0 2 8 1 7 rfl z c p l m)
  (fun p=>b e 5 7 (fun q=>b e 0 6 (fun r=>w e s 0 6 3 5 7 rfl r f h q m)
  (fun r=>b e 0 5 (fun t=>b e 1 3 (fun u=>w e s 0 3 1 7 5 rfl a u l q t)
  (fun u=>b e 2 7 (fun v=>w e s 0 2 7 5 3 rfl z v q h a)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 3 5 rfl z x f h t)
  (fun x=>w e s 1 3 7 2 6 rfl u j v x n))))
  (fun t=>w e s 0 5 1 8 6 rfl t o p g r)))
  (fun q=>w e s 1 5 7 3 8 rfl o q j d p)))))
  (fun m=>b e 0 6 (fun n=>b e 0 5 (fun o=>b e 2 6 (fun p=>w e s 0 2 6 3 5 rfl z p f h o)
  (fun p=>b e 2 7 (fun q=>b e 5 7 (fun r=>w e s 0 2 7 5 3 rfl z q r h a)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 7 1 6 rfl z q l t n)
  (fun t=>b e 1 5 (fun u=>w e s 0 2 7 1 5 rfl z q l u o)
  (fun u=>b e 1 8 (fun v=>b e 1 3 (fun x=>w e s 0 2 7 1 3 rfl z q l x a)
  (fun x=>b e 2 5 (fun y=>w e s 0 2 5 3 6 rfl z y h f n)
  (fun y=>b e 4 6 (fun A=>b e 0 4 (fun B=>w e s 0 4 6 3 5 rfl B A f h o)
  (fun B=>b e 4 8 (fun C=>w e s 0 2 8 4 6 rfl z c C A n)
  (fun C=>w e s 0 4 8 3 7 rfl B C d j m)))
  (fun A=>b e 4 8 (fun B=>b e 2 4 (fun C=>w e s 1 7 2 4 8 rfl l q C B v)
  (fun C=>w e s 1 5 2 4 6 rfl u y C A t))
  (fun B=>w e s 1 3 8 4 6 rfl x d B A t)))))
  (fun v=>w e s 1 5 7 3 8 rfl u r j d v)))))
  (fun q=>w e s 2 6 8 3 7 rfl p g d j q)))
  (fun o=>w e s 0 5 8 3 7 rfl o i d j m))
  (fun n=>w e s 0 6 8 3 7 rfl n g d j m)))
  (fun l=>b e 1 6 (fun m=>b e 1 5 (fun n=>b e 0 5 (fun o=>w e s 0 3 6 1 5 rfl a f m n o)
  (fun o=>b e 0 7 (fun p=>b e 0 6 (fun q=>w e s 0 3 5 1 6 rfl a h n m q)
  (fun q=>b e 1 4 (fun r=>b e 4 6 (fun t=>w e s 1 4 6 3 5 rfl r t f h n)
  (fun t=>b e 4 7 (fun u=>b e 4 8 (fun v=>w e s 0 2 8 4 7 rfl z c v u p)
  (fun v=>w e s 0 5 8 4 6 rfl o i v t q))
  (fun u=>w e s 3 7 4 6 8 rfl j u t g d)))
  (fun r=>b e 4 8 (fun t=>b e 4 7 (fun u=>w e s 0 2 8 4 7 rfl z c t u p)
  (fun u=>b e 4 6 (fun v=>b e 1 8 (fun x=>b e 2 4 (fun y=>w e s 0 2 4 6 3 rfl z y v f a)
  (fun y=>b e 1 3 (fun A=>w e s 0 2 8 1 3 rfl z c x A a)
  (fun A=>b e 5 7 (fun B=>b e 2 7 (fun C=>w e s 0 2 7 5 3 rfl z C B h a)
  (fun C=>w e s 1 3 7 2 4 rfl A j C y r))
  (fun B=>w e s 1 3 8 5 7 rfl A d i B l))))
  (fun x=>w e s 1 4 7 3 8 rfl r u j d x))
  (fun v=>w e s 3 7 4 6 8 rfl j u v g d)))
  (fun t=>w e s 1 4 8 3 7 rfl r t d j l))))
  (fun p=>w e s 0 5 8 3 7 rfl o i d j p)))
  (fun n=>w e s 1 5 8 3 7 rfl n i d j l))
  (fun m=>w e s 1 6 8 3 7 rfl m g d j l)))))
  (fun h=>b e 1 3 (fun i=>b e 1 8 (fun j=>w e s 0 2 8 1 3 rfl z c j i a)
  (fun j=>b e 1 7 (fun l=>b e 2 7 (fun m=>w e s 0 2 7 1 3 rfl z m l i a)
  (fun m=>b e 4 7 (fun n=>b e 4 6 (fun o=>w e s 1 3 6 4 7 rfl i f o n l)
  (fun o=>b e 0 4 (fun p=>w e s 0 3 1 7 4 rfl a i l n p)
  (fun p=>b e 1 5 (fun q=>b e 2 5 (fun r=>w e s 0 2 5 1 3 rfl z r q i a)
  (fun r=>b e 2 6 (fun t=>b e 2 4 (fun u=>b e 3 7 (fun v=>w e s 0 2 4 7 3 rfl z u n v a)
  (fun v=>b e 5 8 (fun x=>b e 4 8 (fun y=>w e s 1 5 8 4 7 rfl q x y n l)
  (fun y=>b e 1 4 (fun A=>w e s 0 2 4 1 3 rfl z u A i a)
  (fun A=>b e 0 7 (fun B=>b e 0 6 (fun C=>w e s 0 6 2 4 7 rfl C t u n B)
  (fun C=>w e s 0 4 1 8 6 rfl p A j g C))
  (fun B=>w e s 0 4 8 3 7 rfl p y d v B))))
  (fun x=>w e s 2 5 8 3 7 rfl r x d v m)))
  (fun u=>b e 4 8 (fun v=>b e 5 8 (fun x=>w e s 1 5 8 4 7 rfl q x v n l)
  (fun x=>w e s 2 4 6 8 5 rfl u o g x r))
  (fun v=>w e s 2 4 8 3 5 rfl u v d h r)))
  (fun t=>w e s 2 5 3 8 6 rfl r h d g t)))
  (fun q=>b e 1 6 (fun r=>b e 0 7 (fun t=>w e s 0 3 6 1 7 rfl a f r l t)
  (fun t=>b e 2 6 (fun u=>w e s 0 2 6 1 3 rfl z u r i a)
  (fun u=>w e s 0 4 6 2 7 rfl p o u m t)))
  (fun r=>w e s 1 5 3 8 6 rfl q h d g r)))))
  (fun n=>b e 1 4 (fun o=>b e 2 4 (fun p=>w e s 0 2 4 1 3 rfl z p o i a)
  (fun p=>b e 2 5 (fun q=>b e 1 5 (fun r=>w e s 0 2 5 1 3 rfl z q r i a)
  (fun r=>b e 1 6 (fun t=>b e 0 7 (fun u=>w e s 0 3 6 1 7 rfl a f t l u)
  (fun u=>b e 0 4 (fun v=>w e s 0 3 6 1 4 rfl a f t o v)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 1 3 rfl z x t i a)
  (fun x=>b e 3 7 (fun y=>b e 4 6 (fun A=>w e s 1 4 6 3 7 rfl o A f y l)
  (fun A=>w e s 0 4 6 2 7 rfl v A x m u))
  (fun y=>w e s 2 6 8 3 7 rfl x g d y m)))))
  (fun t=>w e s 1 5 3 8 6 rfl r h d g t)))
  (fun q=>b e 2 6 (fun r=>b e 3 7 (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 3 rfl z r u i a)
  (fun u=>b e 1 5 (fun v=>b e 0 5 (fun x=>w e s 0 3 7 1 5 rfl a t l v x)
  (fun x=>b e 0 7 (fun y=>w e s 0 2 6 3 7 rfl z r f t y)
  (fun y=>w e s 0 5 2 4 7 rfl x q p n y)))
  (fun v=>w e s 1 5 3 8 6 rfl v h d g u)))
  (fun t=>w e s 2 4 7 3 5 rfl p n t h q))
  (fun r=>w e s 2 5 3 8 6 rfl q h d g r))))
  (fun o=>b e 3 7 (fun p=>b e 1 5 (fun q=>b e 0 5 (fun r=>w e s 0 3 7 1 5 rfl a p l q r)
  (fun r=>b e 0 6 (fun t=>b e 0 7 (fun u=>w e s 0 6 3 1 7 rfl t f i l u)
  (fun u=>b e 1 6 (fun v=>w e s 0 3 7 1 6 rfl a p l v t)
  (fun v=>b e 2 6 (fun x=>b e 2 5 (fun y=>w e s 0 2 5 1 3 rfl z y q i a)
  (fun y=>b e 2 4 (fun A=>b e 0 4 (fun B=>w e s 0 3 6 2 4 rfl a f x A B)
  (fun B=>w e s 0 4 7 2 5 rfl B n m y r))
  (fun A=>w e s 0 5 2 4 7 rfl r y A n u)))
  (fun x=>w e s 1 4 7 2 6 rfl o n m x v))))
  (fun t=>w e s 0 5 3 8 6 rfl r h d g t)))
  (fun q=>b e 1 6 (fun r=>b e 4 8 (fun t=>b e 2 5 (fun u=>b e 0 6 (fun v=>w e s 0 3 7 1 6 rfl a p l r v)
  (fun v=>b e 0 5 (fun x=>b e 0 4 (fun y=>w e s 0 4 8 2 5 rfl y t c u x)
  (fun y=>w e s 0 4 1 8 6 rfl y o j g v))
  (fun x=>w e s 0 5 1 8 6 rfl x q j g v)))
  (fun u=>w e s 1 4 7 2 5 rfl o n m u q))
  (fun t=>w e s 1 4 8 3 5 rfl o t d h q))
  (fun r=>w e s 1 5 3 8 6 rfl q h d g r)))
  (fun p=>w e s 1 4 7 3 8 rfl o n p d j)))))
  (fun l=>b e 5 7 (fun m=>b e 3 7 (fun n=>b e 2 5 (fun o=>w e s 0 2 5 7 3 rfl z o m n a)
  (fun o=>b e 2 6 (fun p=>b e 0 7 (fun q=>w e s 0 2 6 3 7 rfl z p f n q)
  (fun q=>b e 0 6 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 3 6 rfl z t n f r)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 3 rfl z p u i a)
  (fun u=>b e 2 4 (fun v=>b e 4 7 (fun x=>w e s 0 2 4 7 3 rfl z v x n a)
  (fun x=>b e 4 6 (fun y=>w e s 0 2 4 6 3 rfl z v y f a)
  (fun y=>w e s 1 7 4 6 8 rfl l x y g j)))
  (fun v=>b e 4 8 (fun x=>b e 4 6 (fun y=>w e s 0 2 8 4 6 rfl z c x y r)
  (fun y=>w e s 1 6 4 2 7 rfl u y v t l))
  (fun x=>w e s 1 7 2 4 8 rfl l t v x j)))))
  (fun r=>w e s 0 6 8 1 7 rfl r g j l q)))
  (fun p=>w e s 2 5 3 8 6 rfl o h d g p)))
  (fun n=>b e 5 8 (fun o=>b e 1 6 (fun p=>b e 0 7 (fun q=>w e s 0 2 8 5 7 rfl z c o m q)
  (fun q=>b e 0 6 (fun r=>b e 2 6 (fun t=>w e s 0 2 6 1 3 rfl z t p i a)
  (fun t=>b e 2 5 (fun u=>b e 1 5 (fun v=>w e s 0 2 5 1 3 rfl z u v i a)
  (fun v=>b e 4 7 (fun x=>b e 4 8 (fun y=>w e s 2 5 7 4 8 rfl u m x y c)
  (fun y=>b e 0 4 (fun A=>w e s 0 2 5 7 4 rfl z u m x A)
  (fun A=>w e s 0 4 8 1 7 rfl A y j l q)))
  (fun x=>b e 4 6 (fun y=>b e 1 4 (fun A=>w e s 0 3 1 4 6 rfl a i A y r)
  (fun A=>w e s 1 4 7 3 5 rfl A x n h v))
  (fun y=>w e s 1 7 4 6 8 rfl l x y g j))))
  (fun u=>w e s 2 5 3 8 6 rfl u h d g t)))
  (fun r=>w e s 0 6 8 1 7 rfl r g j l q)))
  (fun p=>w e s 1 6 8 3 7 rfl p g d n l))
  (fun o=>w e s 1 7 3 5 8 rfl l n h o j)))
  (fun m=>w e s 1 7 5 3 8 rfl l m h d j))))
  (fun i=>b e 3 7 (fun j=>b e 1 6 (fun l=>b e 1 4 (fun m=>b e 4 7 (fun n=>w e s 1 4 7 3 6 rfl m n j f l)
  (fun n=>b e 0 4 (fun o=>w e s 0 3 6 1 4 rfl a f l m o)
  (fun o=>b e 1 7 (fun p=>b e 4 6 (fun q=>w e s 1 4 6 3 7 rfl m q f j p)
  (fun q=>b e 0 6 (fun r=>w e s 0 3 7 1 6 rfl a j p l r)
  (fun r=>b e 0 7 (fun t=>w e s 0 3 6 1 7 rfl a f l p t)
  (fun t=>b e 4 8 (fun u=>b e 2 7 (fun v=>w e s 1 4 8 2 7 rfl m u c v p)
  (fun v=>b e 2 6 (fun x=>w e s 1 4 8 2 6 rfl m u c x l)
  (fun x=>w e s 0 4 6 2 7 rfl o q x v t)))
  (fun u=>w e s 0 6 8 4 7 rfl r g u n t)))))
  (fun p=>b e 4 8 (fun q=>b e 2 6 (fun r=>w e s 1 4 8 2 6 rfl m q c r l)
  (fun r=>b e 2 5 (fun t=>b e 1 5 (fun u=>w e s 1 4 8 2 5 rfl m q c t u)
  (fun u=>b e 0 5 (fun v=>b e 2 7 (fun x=>w e s 0 3 7 2 5 rfl a j x t v)
  (fun x=>b e 1 8 (fun y=>b e 0 6 (fun A=>w e s 0 2 8 1 6 rfl z c y l A)
  (fun A=>w e s 0 4 7 2 6 rfl o n x r A))
  (fun y=>w e s 1 7 2 6 8 rfl p x r g y)))
  (fun v=>w e s 0 4 7 1 5 rfl o n p u v)))
  (fun t=>w e s 2 5 3 8 6 rfl t h d g r)))
  (fun q=>w e s 1 3 8 4 7 rfl i d q n p)))))
  (fun m=>b e 4 6 (fun n=>b e 2 4 (fun o=>w e s 0 2 4 6 3 rfl z o n f a)
  (fun o=>b e 2 5 (fun p=>b e 5 7 (fun q=>w e s 0 2 5 7 3 rfl z p q j a)
  (fun q=>b e 4 7 (fun r=>b e 0 6 (fun t=>w e s 0 3 7 4 6 rfl a j r n t)
  (fun t=>b e 0 5 (fun u=>b e 2 7 (fun v=>w e s 0 3 7 2 5 rfl a j v p u)
  (fun v=>b e 1 5 (fun x=>w e s 0 3 6 1 5 rfl a f l x u)
  (fun x=>w e s 1 4 2 7 5 rfl m o v q x)))
  (fun u=>w e s 0 5 3 8 6 rfl u h d g t)))
  (fun r=>w e s 1 3 5 7 4 rfl i h q r m)))
  (fun p=>w e s 1 3 5 2 4 rfl i h p o m)))
  (fun n=>w e s 1 3 8 6 4 rfl i d g n m)))
  (fun l=>b e 1 5 (fun m=>b e 5 8 (fun n=>b e 0 5 (fun o=>b e 1 7 (fun p=>w e s 0 3 7 1 5 rfl a j p m o)
  (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 5 rfl z c q m o)
  (fun q=>b e 5 7 (fun r=>b e 0 6 (fun t=>w e s 0 5 7 3 6 rfl o r j f t)
  (fun t=>b e 0 7 (fun u=>w e s 0 2 8 5 7 rfl z c n r u)
  (fun u=>w e s 0 6 8 1 7 rfl t g q p u)))
  (fun r=>w e s 1 7 5 3 8 rfl p r h d q))))
  (fun o=>b e 0 6 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 3 6 rfl z q j f p)
  (fun q=>b e 4 7 (fun r=>b e 0 4 (fun t=>w e s 0 4 7 3 6 rfl t r j f p)
  (fun t=>b e 4 8 (fun u=>b e 1 7 (fun v=>w e s 1 5 8 4 7 rfl m n u r v)
  (fun v=>b e 2 5 (fun x=>b e 5 7 (fun y=>w e s 0 2 5 7 3 rfl z x y j a)
  (fun y=>b e 2 4 (fun A=>w e s 0 2 4 7 3 rfl z A r j a)
  (fun A=>w e s 0 4 2 7 5 rfl t A q y o)))
  (fun x=>w e s 1 3 5 2 7 rfl i h x q v)))
  (fun u=>w e s 0 4 8 3 5 rfl t u d h o)))
  (fun r=>b e 2 5 (fun t=>b e 5 7 (fun u=>w e s 0 2 5 7 3 rfl z t u j a)
  (fun u=>b e 4 8 (fun v=>b e 1 4 (fun x=>w e s 1 4 8 2 5 rfl x v c t m)
  (fun x=>w e s 1 3 5 7 4 rfl i h u r x))
  (fun v=>w e s 3 5 7 4 8 rfl h u r v d)))
  (fun t=>b e 2 6 (fun u=>b e 0 4 (fun v=>b e 4 8 (fun x=>w e s 0 4 8 2 6 rfl v x c u p)
  (fun x=>b e 2 4 (fun y=>w e s 0 3 6 2 4 rfl a f u y v)
  (fun y=>w e s 2 4 8 3 5 rfl y x d h t)))
  (fun v=>w e s 0 4 7 2 5 rfl v r q t o))
  (fun u=>w e s 1 3 5 2 6 rfl i h t u l)))))
  (fun p=>w e s 0 5 3 1 6 rfl o h i l p)))
  (fun n=>w e s 1 3 5 8 6 rfl i h n g l))
  (fun m=>w e s 1 5 3 8 6 rfl m h d g l)))
  (fun j=>b e 1 6 (fun l=>b e 1 4 (fun m=>b e 0 4 (fun n=>w e s 0 3 6 1 4 rfl a f l m n)
  (fun n=>b e 0 5 (fun o=>b e 1 5 (fun p=>w e s 0 3 6 1 5 rfl a f l p o)
  (fun p=>b e 1 7 (fun q=>b e 0 7 (fun r=>w e s 0 3 6 1 7 rfl a f l q r)
  (fun r=>b e 0 6 (fun t=>b e 5 7 (fun u=>w e s 0 5 7 1 6 rfl o u q l t)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 6 rfl z c v l t)
  (fun v=>w e s 1 5 7 3 8 rfl p u j d v)))
  (fun t=>w e s 0 6 8 3 7 rfl t g d j r)))
  (fun q=>b e 5 8 (fun r=>b e 4 7 (fun t=>b e 0 7 (fun u=>b e 2 7 (fun v=>w e s 0 5 8 2 7 rfl o r c v u)
  (fun v=>b e 2 6 (fun x=>b e 2 5 (fun y=>w e s 0 3 6 2 5 rfl a f x y o)
  (fun y=>w e s 1 3 5 2 7 rfl i h y v q))
  (fun x=>w e s 2 6 8 3 7 rfl x g d j v)))
  (fun u=>b e 0 6 (fun v=>b e 2 6 (fun x=>w e s 0 5 8 2 6 rfl o r c x v)
  (fun x=>b e 2 7 (fun y=>b e 2 5 (fun A=>b e 4 8 (fun B=>w e s 2 5 8 4 7 rfl A r B t y)
  (fun B=>w e s 0 4 8 3 7 rfl n B d j u))
  (fun A=>w e s 2 5 3 8 6 rfl A h d g x))
  (fun y=>w e s 2 6 8 3 7 rfl x g d j y)))
  (fun v=>w e s 0 6 8 3 7 rfl v g d j u)))
  (fun t=>b e 4 6 (fun u=>b e 4 8 (fun v=>b e 2 6 (fun x=>w e s 1 4 8 2 6 rfl m v c x l)
  (fun x=>b e 2 7 (fun y=>b e 0 6 (fun A=>w e s 0 2 8 4 6 rfl z c v u A)
  (fun A=>b e 0 7 (fun B=>w e s 0 5 8 2 7 rfl o r c y B)
  (fun B=>w e s 0 6 8 3 7 rfl A g d j B)))
  (fun y=>w e s 2 6 8 3 7 rfl x g d j y)))
  (fun v=>w e s 1 3 8 4 7 rfl i d v t q))
  (fun u=>w e s 3 7 4 6 8 rfl j t u g d)))
  (fun r=>w e s 1 5 8 3 7 rfl p r d j q))))
  (fun o=>b e 0 6 (fun p=>b e 4 8 (fun q=>b e 2 6 (fun r=>w e s 1 4 8 2 6 rfl m q c r l)
  (fun r=>b e 2 7 (fun t=>b e 2 5 (fun u=>b e 1 7 (fun v=>w e s 0 2 7 1 6 rfl z t v l p)
  (fun v=>b e 1 5 (fun x=>w e s 0 2 5 1 6 rfl z u x l p)
  (fun x=>b e 5 8 (fun y=>b e 4 7 (fun A=>w e s 2 5 8 4 7 rfl u y q A t)
  (fun A=>w e s 0 4 7 1 5 rfl n A v x o))
  (fun y=>w e s 1 5 8 3 7 rfl x y d j v))))
  (fun u=>w e s 2 5 3 8 6 rfl u h d g r))
  (fun t=>w e s 2 6 8 3 7 rfl r g d j t)))
  (fun q=>w e s 0 4 8 3 5 rfl n q d h o))
  (fun p=>w e s 0 5 3 8 6 rfl o h d g p))))
  (fun m=>b e 4 6 (fun n=>b e 2 4 (fun o=>w e s 0 2 4 6 3 rfl z o n f a)
  (fun o=>b e 2 7 (fun p=>b e 0 7 (fun q=>b e 4 7 (fun r=>w e s 0 3 6 4 7 rfl a f n r q)
  (fun r=>b e 1 8 (fun t=>b e 1 5 (fun u=>b e 5 7 (fun v=>w e s 1 5 7 2 8 rfl u v p c t)
  (fun v=>w e s 1 3 5 7 4 rfl i h v r m))
  (fun u=>w e s 1 4 7 3 5 rfl m r j h u))
  (fun t=>w e s 1 4 7 3 8 rfl m r j d t)))
  (fun q=>b e 0 6 (fun r=>b e 4 8 (fun t=>w e s 0 2 8 4 6 rfl z c t n r)
  (fun t=>b e 1 7 (fun u=>w e s 0 2 7 1 6 rfl z p u l r)
  (fun u=>w e s 1 4 8 3 7 rfl m t d j u)))
  (fun r=>w e s 0 6 8 3 7 rfl r g d j q)))
  (fun p=>w e s 1 3 7 2 4 rfl i j p o m)))
  (fun n=>w e s 1 3 8 6 4 rfl i d g n m)))
  (fun l=>b e 1 7 (fun m=>b e 1 5 (fun n=>b e 5 8 (fun o=>b e 2 7 (fun p=>w e s 1 5 8 2 7 rfl n o c p m)
  (fun p=>b e 2 6 (fun q=>b e 4 7 (fun r=>b e 4 8 (fun t=>w e s 1 5 8 4 7 rfl n o t r m)
  (fun t=>b e 2 4 (fun u=>b e 4 6 (fun v=>w e s 0 2 4 6 3 rfl z u v f a)
  (fun v=>w e s 1 3 8 4 6 rfl i d t v l))
  (fun u=>w e s 2 4 8 3 7 rfl u t d j p)))
  (fun r=>b e 4 6 (fun t=>b e 2 4 (fun u=>w e s 0 2 4 6 3 rfl z u t f a)
  (fun u=>b e 4 8 (fun v=>b e 2 5 (fun x=>w e s 2 5 8 4 6 rfl x o v t q)
  (fun x=>w e s 2 4 7 3 5 rfl u r j h x))
  (fun v=>w e s 2 4 8 3 7 rfl u v d j p)))
  (fun t=>w e s 1 3 7 4 6 rfl i j r t l)))
  (fun q=>w e s 1 3 7 2 6 rfl i j p q l)))
  (fun o=>w e s 1 3 5 8 6 rfl i h o g l))
  (fun n=>w e s 1 5 3 8 6 rfl n h d g l))
  (fun m=>w e s 1 6 8 3 7 rfl l g d j m)))))))
  (fun f=>b e 5 8 (fun g=>b e 3 5 (fun h=>w e s 0 2 8 5 3 rfl z c g h a)
  (fun h=>b e 4 8 (fun i=>b e 4 7 (fun j=>b e 0 7 (fun l=>w e s 0 2 8 4 7 rfl z c i j l)
  (fun l=>b e 0 6 (fun m=>b e 4 6 (fun n=>w e s 0 2 8 4 6 rfl z c i n m)
  (fun n=>b e 0 4 (fun o=>b e 2 6 (fun p=>w e s 0 4 8 2 6 rfl o i c p m)
  (fun p=>b e 2 5 (fun q=>w e s 0 2 5 8 4 rfl z q g i o)
  (fun q=>b e 6 8 (fun r=>b e 2 4 (fun t=>w e s 0 2 4 8 6 rfl z t i r m)
  (fun t=>w e s 2 4 6 3 5 rfl t n f h q))
  (fun r=>w e s 2 5 3 8 6 rfl q h d r p))))
  (fun o=>b e 3 7 (fun p=>b e 0 5 (fun q=>b e 2 6 (fun r=>w e s 0 5 8 2 6 rfl q g c r m)
  (fun r=>b e 2 7 (fun t=>b e 2 5 (fun u=>w e s 0 3 7 2 5 rfl a p t u q)
  (fun u=>b e 2 4 (fun v=>w e s 0 2 4 7 3 rfl z v j p a)
  (fun v=>w e s 2 4 6 3 5 rfl v n f h u)))
  (fun t=>w e s 0 4 6 2 7 rfl o n r t l)))
  (fun q=>w e s 0 4 6 3 5 rfl o n f h q))
  (fun p=>w e s 0 4 6 3 7 rfl o n f p l))))
  (fun m=>b e 5 7 (fun n=>b e 2 5 (fun o=>w e s 2 5 7 4 8 rfl o n j i c)
  (fun o=>b e 2 4 (fun p=>w e s 2 4 7 5 8 rfl p j n g c)
  (fun p=>b e 4 6 (fun q=>b e 6 8 (fun r=>w e s 4 6 8 5 7 rfl q r g n j)
  (fun r=>b e 2 6 (fun t=>b e 3 7 (fun u=>b e 0 5 (fun v=>b e 1 8 (fun x=>b e 1 5 (fun y=>w e s 0 2 8 1 5 rfl z c x y v)
  (fun y=>b e 1 6 (fun A=>b e 1 4 (fun B=>w e s 1 4 6 2 8 rfl B q t c x)
  (fun B=>b e 1 3 (fun C=>w e s 0 2 6 1 3 rfl z t A C a)
  (fun C=>w e s 1 3 5 2 4 rfl C h o p B)))
  (fun A=>w e s 1 5 3 8 6 rfl y h d r A)))
  (fun x=>b e 1 5 (fun y=>b e 1 7 (fun A=>w e s 0 3 7 1 5 rfl a u A y v)
  (fun A=>w e s 0 6 8 1 7 rfl m r x A l))
  (fun y=>w e s 1 5 3 6 8 rfl y h f r x)))
  (fun v=>w e s 0 5 3 8 6 rfl v h d r m))
  (fun u=>w e s 0 6 8 3 7 rfl m r d u l))
  (fun t=>w e s 2 5 3 8 6 rfl o h d r t)))
  (fun q=>w e s 2 4 6 3 5 rfl p q f h o))))
  (fun n=>w e s 0 6 3 5 7 rfl m f h n l))))
  (fun j=>b e 1 4 (fun l=>b e 0 4 (fun m=>b e 1 8 (fun n=>w e s 0 2 8 1 4 rfl z c n l m)
  (fun n=>b e 2 5 (fun o=>w e s 0 2 5 8 4 rfl z o g i m)
  (fun o=>b e 1 7 (fun p=>b e 5 7 (fun q=>w e s 1 4 8 5 7 rfl l i g q p)
  (fun q=>b e 4 6 (fun r=>b e 0 6 (fun t=>w e s 0 2 8 4 6 rfl z c i r t)
  (fun t=>b e 0 7 (fun u=>b e 3 7 (fun v=>w e s 0 3 7 1 4 rfl a v p l m)
  (fun v=>b e 2 4 (fun x=>w e s 0 2 4 1 7 rfl z x l p u)
  (fun x=>w e s 2 4 7 3 5 rfl x j v h o)))
  (fun u=>w e s 0 6 3 5 7 rfl t f h q u)))
  (fun r=>w e s 3 5 7 4 6 rfl h q j r f)))
  (fun p=>b e 5 7 (fun q=>b e 0 7 (fun r=>w e s 0 2 8 5 7 rfl z c g q r)
  (fun r=>b e 2 4 (fun t=>b e 2 7 (fun u=>w e s 2 4 8 5 7 rfl t i g q u)
  (fun u=>b e 1 3 (fun v=>w e s 0 2 4 1 3 rfl z t l v a)
  (fun v=>w e s 1 3 5 2 7 rfl v h o u p)))
  (fun t=>b e 4 6 (fun u=>b e 1 5 (fun v=>b e 1 6 (fun x=>w e s 1 5 8 4 6 rfl v g i u x)
  (fun x=>b e 2 6 (fun y=>b e 6 8 (fun A=>w e s 0 2 6 8 4 rfl z y A i m)
  (fun A=>b e 0 6 (fun B=>w e s 0 2 8 4 6 rfl z c i u B)
  (fun B=>w e s 0 6 8 1 7 rfl B A n p r)))
  (fun y=>w e s 1 6 2 4 7 rfl x y t j p)))
  (fun v=>w e s 1 5 2 4 7 rfl v o t j p))
  (fun u=>w e s 2 4 6 3 5 rfl t u f h o))))
  (fun q=>w e s 1 7 5 3 8 rfl p q h d n)))))
  (fun m=>b e 1 7 (fun n=>b e 5 7 (fun o=>w e s 1 4 8 5 7 rfl l i g o n)
  (fun o=>b e 4 6 (fun p=>b e 2 7 (fun q=>w e s 1 4 8 2 7 rfl l i c q n)
  (fun q=>b e 2 6 (fun r=>b e 2 5 (fun t=>w e s 2 5 8 4 6 rfl t g i p r)
  (fun t=>b e 1 8 (fun u=>w e s 1 4 6 2 8 rfl l p r c u)
  (fun u=>b e 0 5 (fun v=>b e 0 6 (fun x=>w e s 0 2 8 4 6 rfl z c i p x)
  (fun x=>b e 3 7 (fun y=>b e 1 5 (fun A=>w e s 0 3 7 1 5 rfl a y n A v)
  (fun A=>b e 6 8 (fun B=>w e s 0 2 6 8 5 rfl z r B g v)
  (fun B=>w e s 1 5 3 6 8 rfl A h f B u)))
  (fun y=>w e s 0 4 7 3 6 rfl m j y f x)))
  (fun v=>w e s 0 4 7 2 5 rfl m j q t v))))
  (fun r=>w e s 2 6 3 5 7 rfl r f h o q)))
  (fun p=>w e s 3 5 7 4 6 rfl h o j p f)))
  (fun n=>b e 0 6 (fun o=>b e 4 6 (fun p=>w e s 0 2 8 4 6 rfl z c i p o)
  (fun p=>b e 1 3 (fun q=>b e 1 8 (fun r=>w e s 0 2 8 1 3 rfl z c r q a)
  (fun r=>b e 6 8 (fun t=>b e 2 5 (fun u=>w e s 0 2 5 8 6 rfl z u g t o)
  (fun u=>b e 2 4 (fun v=>w e s 0 2 4 1 3 rfl z v l q a)
  (fun v=>w e s 2 4 6 3 5 rfl v p f h u)))
  (fun t=>w e s 1 7 4 6 8 rfl n j p t r)))
  (fun q=>w e s 1 3 6 4 7 rfl q f p j n)))
  (fun o=>b e 3 7 (fun p=>b e 1 6 (fun q=>b e 2 6 (fun r=>w e s 1 4 8 2 6 rfl l i c r q)
  (fun r=>b e 2 7 (fun t=>b e 1 5 (fun u=>b e 4 6 (fun v=>w e s 1 5 8 4 6 rfl u g i v q)
  (fun v=>b e 5 7 (fun x=>b e 2 4 (fun y=>w e s 1 4 2 7 5 rfl l y t x u)
  (fun y=>b e 2 5 (fun A=>w e s 0 2 5 7 3 rfl z A x p a)
  (fun A=>w e s 2 4 6 3 5 rfl y v f h A)))
  (fun x=>w e s 3 5 7 4 6 rfl h x j v f)))
  (fun u=>b e 0 5 (fun v=>b e 0 7 (fun x=>w e s 0 5 8 2 7 rfl v g c t x)
  (fun x=>b e 2 4 (fun y=>w e s 0 2 4 8 5 rfl z y i g v)
  (fun y=>w e s 0 6 2 4 7 rfl o r y j x)))
  (fun v=>w e s 0 4 7 1 5 rfl m j n u v)))
  (fun t=>w e s 0 4 7 2 6 rfl m j t r o)))
  (fun q=>w e s 0 4 7 1 6 rfl m j n q o))
  (fun p=>w e s 0 4 7 3 6 rfl m j p f o)))))
  (fun l=>b e 4 6 (fun m=>b e 0 6 (fun n=>w e s 0 2 8 4 6 rfl z c i m n)
  (fun n=>b e 0 4 (fun o=>b e 6 8 (fun p=>w e s 0 2 8 6 4 rfl z c p m o)
  (fun p=>b e 0 5 (fun q=>b e 2 5 (fun r=>w e s 0 2 5 8 4 rfl z r g i o)
  (fun r=>b e 2 6 (fun t=>b e 2 4 (fun u=>w e s 0 2 4 8 5 rfl z u i g q)
  (fun u=>b e 3 7 (fun v=>b e 1 3 (fun x=>b e 1 8 (fun y=>w e s 0 2 8 1 3 rfl z c y x a)
  (fun y=>b e 1 5 (fun A=>b e 1 6 (fun B=>w e s 0 2 6 1 3 rfl z t B x a)
  (fun B=>b e 0 7 (fun C=>w e s 0 5 1 3 7 rfl q A x v C)
  (fun C=>w e s 0 6 1 4 7 rfl n B l j C)))
  (fun A=>w e s 1 5 3 6 8 rfl A h f p y)))
  (fun x=>w e s 1 3 5 2 4 rfl x h r u l))
  (fun v=>w e s 2 4 7 3 5 rfl u j v h r)))
  (fun t=>w e s 2 5 3 8 6 rfl r h d p t)))
  (fun q=>w e s 0 5 3 8 6 rfl q h d p n)))
  (fun o=>b e 1 3 (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 3 rfl z c q p a)
  (fun q=>b e 6 8 (fun r=>b e 5 7 (fun t=>b e 0 7 (fun u=>w e s 0 2 8 5 7 rfl z c g t u)
  (fun u=>b e 1 6 (fun v=>b e 1 7 (fun x=>w e s 1 6 8 5 7 rfl v r g t x)
  (fun x=>b e 1 5 (fun y=>w e s 1 5 8 4 6 rfl y g i m v)
  (fun y=>b e 0 5 (fun A=>b e 2 6 (fun B=>w e s 0 2 6 1 3 rfl z B v p a)
  (fun B=>b e 2 4 (fun C=>w e s 0 2 4 8 5 rfl z C i g A)
  (fun C=>w e s 0 6 2 4 7 rfl n B C j u)))
  (fun A=>w e s 0 4 7 1 5 rfl o j x y A))))
  (fun v=>w e s 0 6 1 4 7 rfl n v l j u)))
  (fun t=>b e 1 7 (fun u=>b e 2 7 (fun v=>w e s 0 2 7 1 3 rfl z v u p a)
  (fun v=>b e 2 6 (fun x=>b e 2 5 (fun y=>w e s 2 5 8 4 6 rfl y g i m x)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 6 8 5 rfl z x r g A)
  (fun A=>w e s 0 4 7 2 5 rfl o j v y A)))
  (fun x=>w e s 0 4 7 2 6 rfl o j v x n)))
  (fun u=>w e s 1 7 5 3 8 rfl u t h d q)))
  (fun r=>w e s 0 4 1 8 6 rfl o l q r n)))
  (fun p=>w e s 0 4 1 3 6 rfl o l p f n))))
  (fun m=>b e 5 7 (fun n=>b e 1 8 (fun o=>b e 1 5 (fun p=>b e 0 7 (fun q=>w e s 0 2 8 5 7 rfl z c g n q)
  (fun q=>b e 0 5 (fun r=>w e s 0 2 8 1 5 rfl z c o p r)
  (fun r=>b e 0 4 (fun t=>b e 1 3 (fun u=>w e s 0 2 8 1 3 rfl z c o u a)
  (fun u=>b e 6 8 (fun v=>b e 1 7 (fun x=>b e 2 5 (fun y=>w e s 0 2 5 8 4 rfl z y g i t)
  (fun y=>b e 1 6 (fun A=>w e s 1 6 8 5 7 rfl A v g n x)
  (fun A=>b e 2 6 (fun B=>w e s 0 2 6 8 4 rfl z B v i t)
  (fun B=>w e s 1 3 5 2 6 rfl u h y B A))))
  (fun x=>w e s 0 5 3 1 7 rfl r h u x q))
  (fun v=>w e s 1 3 8 6 4 rfl u d v m l)))
  (fun t=>w e s 0 4 6 3 5 rfl t m f h r))))
  (fun p=>w e s 1 4 6 3 5 rfl l m f h p))
  (fun o=>w e s 1 4 6 3 8 rfl l m f d o))
  (fun n=>w e s 3 5 7 4 6 rfl h n j m f)))))
  (fun i=>b e 1 4 (fun j=>b e 1 8 (fun l=>b e 0 4 (fun m=>w e s 0 2 8 1 4 rfl z c l j m)
  (fun m=>b e 0 6 (fun n=>b e 0 5 (fun o=>b e 2 6 (fun p=>w e s 0 5 8 2 6 rfl o g c p n)
  (fun p=>b e 2 4 (fun q=>b e 2 5 (fun r=>w e s 1 4 2 5 8 rfl j q r g l)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 4 1 6 rfl z q j t n)
  (fun t=>b e 1 3 (fun u=>w e s 0 2 4 1 3 rfl z q j u a)
  (fun u=>w e s 1 3 5 2 6 rfl u h r p t))))
  (fun q=>w e s 2 4 8 3 6 rfl q i d f p)))
  (fun o=>w e s 0 4 8 3 5 rfl m i d h o))
  (fun n=>w e s 0 4 8 3 6 rfl m i d f n)))
  (fun l=>b e 2 4 (fun m=>b e 1 5 (fun n=>w e s 1 4 2 8 5 rfl j m c g n)
  (fun n=>b e 6 8 (fun o=>b e 1 6 (fun p=>w e s 1 4 2 8 6 rfl j m c o p)
  (fun p=>b e 1 3 (fun q=>w e s 0 2 4 1 3 rfl z m j q a)
  (fun q=>b e 4 6 (fun r=>b e 2 5 (fun t=>w e s 2 4 6 8 5 rfl m r o g t)
  (fun t=>b e 2 6 (fun u=>b e 0 4 (fun v=>w e s 0 2 8 6 4 rfl z c o r v)
  (fun v=>b e 0 5 (fun x=>w e s 0 2 6 8 5 rfl z u o g x)
  (fun x=>w e s 0 4 8 1 5 rfl v i l n x)))
  (fun u=>w e s 1 3 5 2 6 rfl q h t u p)))
  (fun r=>w e s 1 3 6 4 8 rfl q f r i l))))
  (fun o=>w e s 1 5 3 6 8 rfl n h f o l)))
  (fun m=>b e 2 6 (fun n=>b e 2 5 (fun o=>b e 1 5 (fun p=>b e 4 6 (fun q=>w e s 1 4 6 2 5 rfl j q n o p)
  (fun q=>b e 1 3 (fun r=>w e s 0 2 5 1 3 rfl z o p r a)
  (fun r=>w e s 1 3 6 4 8 rfl r f q i l)))
  (fun p=>b e 6 8 (fun q=>b e 0 5 (fun r=>w e s 0 2 6 8 5 rfl z n q g r)
  (fun r=>b e 0 4 (fun t=>b e 4 6 (fun u=>w e s 0 2 8 6 4 rfl z c q u t)
  (fun u=>b e 1 3 (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 3 rfl z n x v a)
  (fun x=>b e 0 6 (fun y=>w e s 0 2 5 8 6 rfl z o g q y)
  (fun y=>b e 5 7 (fun A=>b e 2 7 (fun B=>w e s 2 6 8 5 7 rfl n q g A B)
  (fun B=>b e 3 7 (fun C=>w e s 0 2 5 7 3 rfl z o A C a)
  (fun C=>w e s 2 4 6 3 7 rfl m u f C B)))
  (fun A=>b e 4 7 (fun B=>b e 1 7 (fun C=>w e s 0 3 1 7 4 rfl a v C B t)
  (fun C=>w e s 0 5 7 1 6 rfl r A C x y))
  (fun B=>w e s 0 5 7 4 6 rfl r A B u y)))))
  (fun v=>w e s 1 3 6 4 8 rfl v f u i l)))
  (fun t=>w e s 0 4 8 1 5 rfl t i l p r)))
  (fun q=>w e s 1 5 3 6 8 rfl p h f q l)))
  (fun o=>w e s 2 4 8 3 5 rfl m i d h o))
  (fun n=>w e s 2 4 8 3 6 rfl m i d f n))))
  (fun j=>b e 1 6 (fun l=>b e 1 5 (fun m=>b e 2 6 (fun n=>w e s 1 5 8 2 6 rfl m g c n l)
  (fun n=>b e 2 4 (fun o=>b e 1 7 (fun p=>b e 2 7 (fun q=>w e s 1 5 8 2 7 rfl m g c q p)
  (fun q=>b e 5 7 (fun r=>b e 4 7 (fun t=>w e s 2 4 7 5 8 rfl o t r g c)
  (fun t=>b e 6 8 (fun u=>w e s 1 6 8 5 7 rfl l u g r p)
  (fun u=>w e s 2 6 8 4 7 rfl n u i t q)))
  (fun r=>w e s 2 6 3 5 7 rfl n f h r q)))
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 0 2 4 7 3 rfl z o r q a)
  (fun r=>b e 5 7 (fun t=>b e 1 3 (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 3 rfl z c v u a)
  (fun v=>b e 4 6 (fun x=>b e 2 5 (fun y=>w e s 0 2 5 1 3 rfl z y m u a)
  (fun y=>b e 6 8 (fun A=>b e 0 4 (fun B=>w e s 0 2 8 6 4 rfl z c A x B)
  (fun B=>b e 0 7 (fun C=>w e s 0 2 8 5 7 rfl z c g t C)
  (fun C=>w e s 0 4 8 1 7 rfl B i v p C)))
  (fun A=>w e s 2 5 3 8 6 rfl y h d A n)))
  (fun x=>w e s 1 4 6 3 8 rfl j x f d v)))
  (fun u=>w e s 1 3 8 4 7 rfl u d i r p))
  (fun t=>w e s 3 5 7 4 8 rfl h t r i d)))
  (fun q=>w e s 1 4 8 3 7 rfl j i d q p)))
  (fun o=>w e s 2 4 8 3 6 rfl o i d f n)))
  (fun m=>w e s 1 4 8 3 5 rfl j i d h m))
  (fun l=>w e s 1 4 8 3 6 rfl j i d f l)))))
  (fun g=>b e 3 7 (fun h=>b e 1 3 (fun i=>b e 1 8 (fun j=>w e s 0 2 8 1 3 rfl z c j i a)
  (fun j=>b e 2 5 (fun l=>b e 5 7 (fun m=>w e s 0 2 5 7 3 rfl z l m h a)
  (fun m=>b e 1 5 (fun n=>w e s 0 2 5 1 3 rfl z l n i a)
  (fun n=>b e 1 6 (fun o=>b e 2 6 (fun p=>w e s 0 2 6 1 3 rfl z p o i a)
  (fun p=>b e 1 4 (fun q=>b e 2 4 (fun r=>w e s 0 2 4 1 3 rfl z r q i a)
  (fun r=>b e 4 8 (fun t=>b e 0 6 (fun u=>b e 0 7 (fun v=>w e s 0 6 1 3 7 rfl u o i h v)
  (fun v=>b e 1 7 (fun x=>w e s 0 3 7 1 6 rfl a h x o u)
  (fun x=>b e 3 5 (fun y=>b e 0 5 (fun A=>w e s 0 5 3 1 6 rfl A y i o u)
  (fun A=>w e s 0 5 8 1 7 rfl A g j x v))
  (fun y=>w e s 1 7 5 3 8 rfl x m y d j))))
  (fun u=>b e 0 5 (fun v=>b e 0 4 (fun x=>w e s 0 4 8 2 5 rfl x t c l v)
  (fun x=>b e 2 7 (fun y=>w e s 0 3 7 2 5 rfl a h y l v)
  (fun y=>b e 3 5 (fun A=>b e 4 7 (fun B=>b e 4 6 (fun C=>w e s 1 3 7 4 6 rfl i h B C o)
  (fun C=>b e 0 7 (fun D=>w e s 0 2 5 3 7 rfl z l A h D)
  (fun D=>w e s 0 4 6 2 7 rfl x C p y D)))
  (fun B=>w e s 0 4 7 2 6 rfl x B y p u))
  (fun A=>w e s 2 6 3 5 7 rfl p f A m y))))
  (fun v=>w e s 0 5 8 3 6 rfl v g d f u)))
  (fun t=>w e s 2 4 8 3 6 rfl r t d f p)))
  (fun q=>b e 4 7 (fun r=>b e 4 6 (fun t=>w e s 1 3 7 4 6 rfl i h r t o)
  (fun t=>w e s 1 4 6 3 8 rfl q t f d j))
  (fun r=>w e s 1 4 7 5 8 rfl q r m g j))))
  (fun o=>w e s 1 5 8 3 6 rfl n g d f o))))
  (fun l=>b e 2 6 (fun m=>b e 1 6 (fun n=>w e s 0 2 6 1 3 rfl z m n i a)
  (fun n=>b e 3 5 (fun o=>b e 1 5 (fun p=>b e 1 4 (fun q=>b e 4 7 (fun r=>w e s 1 4 7 3 5 rfl q r h o p)
  (fun r=>b e 0 4 (fun t=>w e s 0 3 5 1 4 rfl a o p q t)
  (fun t=>b e 2 4 (fun u=>w e s 0 2 4 1 3 rfl z u q i a)
  (fun u=>b e 0 5 (fun v=>b e 0 7 (fun x=>w e s 0 5 1 3 7 rfl v p i h x)
  (fun x=>b e 5 7 (fun y=>b e 1 7 (fun A=>w e s 0 3 1 7 5 rfl a i A y v)
  (fun A=>b e 2 7 (fun B=>w e s 0 2 7 3 5 rfl z B h o v)
  (fun B=>w e s 1 7 2 5 8 rfl A B l g j)))
  (fun y=>w e s 0 4 2 5 7 rfl t u l y x)))
  (fun v=>b e 0 6 (fun x=>b e 2 7 (fun y=>w e s 0 3 7 2 6 rfl a h y m x)
  (fun y=>w e s 0 4 7 2 5 rfl t r y l v))
  (fun x=>w e s 0 5 8 1 6 rfl v g j n x))))))
  (fun q=>b e 4 8 (fun r=>b e 4 6 (fun t=>b e 2 4 (fun u=>b e 0 6 (fun v=>w e s 0 2 8 4 6 rfl z c r t v)
  (fun v=>b e 0 5 (fun x=>b e 0 7 (fun y=>w e s 0 5 1 3 7 rfl x p i h y)
  (fun y=>b e 4 7 (fun A=>w e s 0 2 4 7 3 rfl z u A h a)
  (fun A=>w e s 0 6 1 4 7 rfl v n q A y)))
  (fun x=>w e s 0 5 8 1 6 rfl x g j n v)))
  (fun u=>w e s 1 4 2 5 8 rfl q u l g j))
  (fun t=>w e s 1 4 6 3 8 rfl q t f d j))
  (fun r=>w e s 1 4 8 3 6 rfl q r d f n)))
  (fun p=>w e s 1 5 8 3 6 rfl p g d f n))
  (fun o=>w e s 1 6 3 5 8 rfl n f o g j)))
  (fun m=>w e s 2 5 8 3 6 rfl l g d f m))))
  (fun i=>b e 1 4 (fun j=>b e 1 7 (fun l=>b e 0 4 (fun m=>w e s 0 3 7 1 4 rfl a h l j m)
  (fun m=>b e 0 6 (fun n=>b e 1 6 (fun o=>w e s 0 3 7 1 6 rfl a h l o n)
  (fun o=>b e 1 5 (fun p=>b e 0 5 (fun q=>w e s 0 3 7 1 5 rfl a h l p q)
  (fun q=>b e 2 5 (fun r=>b e 4 8 (fun t=>w e s 1 4 8 2 5 rfl j t c r p)
  (fun t=>b e 4 6 (fun u=>b e 2 6 (fun v=>w e s 1 4 6 2 5 rfl j u v r p)
  (fun v=>b e 2 4 (fun x=>b e 5 7 (fun y=>w e s 0 2 5 7 3 rfl z r y h a)
  (fun y=>b e 0 7 (fun A=>w e s 0 2 4 1 7 rfl z x j l A)
  (fun A=>w e s 0 4 8 5 7 rfl m t g y A)))
  (fun x=>w e s 2 4 8 3 6 rfl x t d f v)))
  (fun u=>w e s 1 3 8 4 6 rfl i d t u o)))
  (fun r=>b e 2 6 (fun t=>b e 2 7 (fun u=>w e s 0 3 7 2 6 rfl a h u t n)
  (fun u=>b e 4 7 (fun v=>b e 3 5 (fun x=>w e s 1 4 7 3 5 rfl j v h x p)
  (fun x=>b e 4 8 (fun y=>b e 4 6 (fun A=>w e s 0 2 8 4 6 rfl z c y A n)
  (fun A=>w e s 0 4 6 3 5 rfl m A f x q))
  (fun y=>w e s 0 4 8 3 5 rfl m y d x q)))
  (fun v=>w e s 0 4 7 2 5 rfl m v u r q)))
  (fun t=>w e s 2 5 8 3 6 rfl r g d f t))))
  (fun p=>w e s 1 5 8 3 6 rfl p g d f o)))
  (fun n=>b e 0 5 (fun o=>b e 4 8 (fun p=>b e 2 7 (fun q=>w e s 1 4 8 2 7 rfl j p c q l)
  (fun q=>b e 1 5 (fun r=>w e s 0 3 7 1 5 rfl a h l r o)
  (fun r=>b e 1 6 (fun t=>b e 2 6 (fun u=>w e s 1 4 8 2 6 rfl j p c u t)
  (fun u=>b e 6 8 (fun v=>b e 4 7 (fun x=>w e s 1 6 8 4 7 rfl t v p x l)
  (fun x=>w e s 0 4 7 2 6 rfl m x q u n))
  (fun v=>w e s 1 3 6 8 5 rfl i f v g r)))
  (fun t=>w e s 1 5 8 3 6 rfl r g d f t))))
  (fun p=>w e s 0 4 8 3 6 rfl m p d f n))
  (fun o=>w e s 0 5 8 3 6 rfl o g d f n))))
  (fun l=>b e 5 7 (fun m=>b e 2 5 (fun n=>w e s 0 2 5 7 3 rfl z n m h a)
  (fun n=>b e 2 6 (fun o=>b e 4 7 (fun p=>b e 2 4 (fun q=>w e s 0 2 4 7 3 rfl z q p h a)
  (fun q=>b e 4 6 (fun r=>b e 1 8 (fun t=>w e s 1 4 6 2 8 rfl j r o c t)
  (fun t=>b e 2 7 (fun u=>b e 6 8 (fun v=>w e s 2 7 4 6 8 rfl u p r v c)
  (fun v=>b e 1 6 (fun x=>w e s 1 4 7 2 6 rfl j p u o x)
  (fun x=>b e 3 5 (fun y=>w e s 0 2 7 5 3 rfl z u m y a)
  (fun y=>w e s 1 3 5 8 6 rfl i y g v x))))
  (fun u=>w e s 1 7 2 5 8 rfl l u n g t)))
  (fun r=>b e 3 5 (fun t=>b e 1 5 (fun u=>w e s 1 4 7 3 5 rfl j p h t u)
  (fun u=>b e 1 6 (fun v=>b e 4 8 (fun x=>w e s 1 4 8 2 6 rfl j x c o v)
  (fun x=>b e 1 8 (fun y=>b e 0 4 (fun A=>w e s 0 2 6 1 4 rfl z o v j A)
  (fun A=>b e 0 6 (fun B=>w e s 0 2 8 1 6 rfl z c y v B)
  (fun B=>w e s 0 4 8 3 6 rfl A x d f B)))
  (fun y=>w e s 1 3 6 4 8 rfl i f r x y)))
  (fun v=>w e s 1 5 2 4 6 rfl u n q r v)))
  (fun t=>w e s 2 4 6 3 5 rfl q r f t n))))
  (fun p=>b e 4 8 (fun q=>b e 1 6 (fun r=>w e s 1 4 8 2 6 rfl j q c o r)
  (fun r=>b e 4 6 (fun t=>b e 1 8 (fun u=>w e s 1 4 6 2 8 rfl j t o c u)
  (fun u=>b e 2 7 (fun v=>b e 3 5 (fun x=>w e s 0 2 7 5 3 rfl z v m x a)
  (fun x=>w e s 1 6 3 5 8 rfl r f x g u))
  (fun v=>w e s 1 7 2 5 8 rfl l v n g u)))
  (fun t=>w e s 1 3 6 4 7 rfl i f t p l)))
  (fun q=>w e s 1 3 8 4 7 rfl i d q p l)))
  (fun o=>w e s 2 5 8 3 6 rfl n g d f o)))
  (fun m=>w e s 1 3 8 5 7 rfl i d g m l)))
  (fun j=>b e 4 8 (fun l=>b e 0 6 (fun m=>b e 4 6 (fun n=>w e s 0 2 8 4 6 rfl z c l n m)
  (fun n=>b e 1 8 (fun o=>b e 6 8 (fun p=>b e 1 6 (fun q=>w e s 0 2 8 1 6 rfl z c o q m)
  (fun q=>b e 1 5 (fun r=>b e 0 5 (fun t=>w e s 0 2 8 1 5 rfl z c o r t)
  (fun t=>b e 2 4 (fun u=>w e s 0 2 4 8 6 rfl z u l p m)
  (fun u=>b e 2 6 (fun v=>b e 2 5 (fun x=>w e s 1 5 2 6 8 rfl r x v p o)
  (fun x=>b e 0 4 (fun y=>w e s 0 2 6 8 4 rfl z v p l y)
  (fun y=>b e 2 7 (fun A=>w e s 0 3 7 2 6 rfl a h A v m)
  (fun A=>b e 1 7 (fun B=>b e 0 7 (fun C=>w e s 0 2 8 1 7 rfl z c o B C)
  (fun C=>b e 4 7 (fun D=>b e 5 7 (fun E=>w e s 1 5 7 4 8 rfl r E D l o)
  (fun E=>w e s 0 4 2 5 7 rfl y u x E C))
  (fun D=>w e s 0 4 7 2 5 rfl y D A x t)))
  (fun B=>w e s 1 6 4 2 7 rfl q n u A B)))))
  (fun v=>w e s 1 3 6 2 4 rfl i f v u j))))
  (fun r=>w e s 1 5 8 3 6 rfl r g d f q)))
  (fun p=>w e s 1 3 8 6 4 rfl i d p n j))
  (fun o=>w e s 1 4 6 3 8 rfl j n f d o)))
  (fun m=>b e 0 5 (fun n=>b e 0 4 (fun o=>b e 2 5 (fun p=>w e s 0 4 8 2 5 rfl o l c p n)
  (fun p=>b e 2 6 (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 4 rfl z q r l o)
  (fun r=>b e 1 5 (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 5 rfl z c u t n)
  (fun u=>b e 2 4 (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 5 rfl z q x t n)
  (fun x=>b e 3 5 (fun y=>b e 4 7 (fun A=>w e s 0 2 4 7 3 rfl z v A h a)
  (fun A=>b e 0 7 (fun B=>b e 2 7 (fun C=>w e s 0 2 7 3 5 rfl z C h y n)
  (fun C=>b e 1 7 (fun D=>w e s 0 3 5 1 7 rfl a y t D B)
  (fun D=>w e s 1 7 2 5 8 rfl D C p g u)))
  (fun B=>w e s 0 6 1 4 7 rfl m x j A B)))
  (fun y=>w e s 1 3 5 8 6 rfl i y g r x)))
  (fun v=>w e s 1 4 2 5 8 rfl j v p g u)))
  (fun t=>w e s 1 3 6 8 5 rfl i f r g t)))
  (fun q=>w e s 2 5 8 3 6 rfl p g d f q)))
  (fun o=>w e s 0 4 1 3 6 rfl o j i f m))
  (fun n=>w e s 0 5 8 3 6 rfl n g d f m)))
  (fun l=>b e 1 6 (fun m=>b e 6 8 (fun n=>b e 3 5 (fun o=>b e 1 7 (fun p=>b e 2 7 (fun q=>w e s 1 6 8 2 7 rfl m n c q p)
  (fun q=>b e 0 6 (fun r=>w e s 0 3 7 1 6 rfl a h p m r)
  (fun r=>b e 0 5 (fun t=>b e 0 4 (fun u=>b e 4 7 (fun v=>w e s 0 4 7 3 5 rfl u v h o t)
  (fun v=>b e 2 5 (fun x=>b e 1 5 (fun y=>w e s 0 3 7 1 5 rfl a h p y t)
  (fun y=>b e 2 4 (fun A=>w e s 0 3 5 2 4 rfl a o x A u)
  (fun A=>b e 5 7 (fun B=>w e s 0 2 5 7 3 rfl z x B h a)
  (fun B=>w e s 1 4 2 7 5 rfl j A q B y))))
  (fun x=>w e s 2 5 8 4 7 rfl x g l v q)))
  (fun u=>w e s 0 4 1 3 6 rfl u j i f r))
  (fun t=>w e s 0 5 8 3 6 rfl t g d f r))))
  (fun p=>b e 5 7 (fun q=>b e 4 7 (fun r=>b e 0 4 (fun t=>w e s 0 3 5 7 4 rfl a o q r t)
  (fun t=>b e 0 6 (fun u=>b e 4 6 (fun v=>w e s 0 3 7 4 6 rfl a h r v u)
  (fun v=>b e 1 8 (fun x=>w e s 0 2 8 1 6 rfl z c x m u)
  (fun x=>w e s 1 3 6 4 8 rfl i f v l x)))
  (fun u=>w e s 0 4 1 3 6 rfl t j i f u)))
  (fun r=>w e s 1 3 8 4 7 rfl i d l r p))
  (fun q=>w e s 1 3 8 5 7 rfl i d g q p)))
  (fun o=>w e s 1 3 5 8 4 rfl i o g l j))
  (fun n=>w e s 1 3 6 8 4 rfl i f n l j))
  (fun m=>w e s 1 4 8 3 6 rfl j l d f m)))))
  (fun h=>b e 4 8 (fun i=>b e 1 8 (fun j=>b e 1 3 (fun l=>w e s 0 2 8 1 3 rfl z c j l a)
  (fun l=>b e 1 5 (fun m=>b e 0 5 (fun n=>w e s 0 2 8 1 5 rfl z c j m n)
  (fun n=>b e 0 7 (fun o=>b e 0 6 (fun p=>b e 4 7 (fun q=>w e s 0 2 8 4 7 rfl z c i q o)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 8 4 6 rfl z c i r p)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 8 1 6 rfl z c j t p)
  (fun t=>w e s 1 3 7 4 6 rfl l h q r t))))
  (fun p=>w e s 0 5 8 3 6 rfl n g d f p))
  (fun o=>w e s 0 5 8 3 7 rfl n g d h o)))
  (fun m=>b e 1 7 (fun n=>b e 1 6 (fun o=>b e 6 8 (fun p=>b e 4 7 (fun q=>w e s 1 6 8 4 7 rfl o p i q n)
  (fun q=>b e 2 7 (fun r=>w e s 1 6 8 2 7 rfl o p c r n)
  (fun r=>b e 2 5 (fun t=>b e 0 7 (fun u=>w e s 0 2 8 1 7 rfl z c j n u)
  (fun u=>b e 0 5 (fun v=>b e 0 6 (fun x=>w e s 0 2 8 1 6 rfl z c j o x)
  (fun x=>b e 0 4 (fun y=>w e s 0 4 8 2 5 rfl y i c t v)
  (fun y=>w e s 0 4 7 3 6 rfl y q h f x)))
  (fun v=>w e s 0 5 1 3 7 rfl v m l h u)))
  (fun t=>w e s 1 3 7 2 5 rfl l h r t m))))
  (fun p=>w e s 1 3 6 8 5 rfl l f p g m))
  (fun o=>w e s 1 5 8 3 6 rfl m g d f o))
  (fun n=>w e s 1 5 8 3 7 rfl m g d h n))))
  (fun j=>b e 6 8 (fun l=>b e 1 4 (fun m=>b e 1 6 (fun n=>b e 2 6 (fun o=>w e s 1 4 8 2 6 rfl m i c o n)
  (fun o=>b e 2 5 (fun p=>b e 1 5 (fun q=>w e s 1 4 8 2 5 rfl m i c p q)
  (fun q=>b e 1 7 (fun r=>b e 4 7 (fun t=>w e s 1 6 8 4 7 rfl n l i t r)
  (fun t=>b e 2 4 (fun u=>w e s 1 4 2 8 6 rfl m u c l n)
  (fun u=>w e s 2 4 7 3 6 rfl u t h f o)))
  (fun r=>w e s 1 5 8 3 7 rfl q g d h r)))
  (fun p=>w e s 2 5 8 3 6 rfl p g d f o)))
  (fun n=>b e 1 5 (fun o=>b e 2 5 (fun p=>w e s 1 4 8 2 5 rfl m i c p o)
  (fun p=>b e 2 7 (fun q=>b e 2 6 (fun r=>b e 4 7 (fun t=>w e s 2 6 8 4 7 rfl r l i t q)
  (fun t=>b e 1 7 (fun u=>w e s 1 4 8 2 7 rfl m i c q u)
  (fun u=>b e 0 4 (fun v=>w e s 0 2 6 8 4 rfl z r l i v)
  (fun v=>b e 0 6 (fun x=>b e 0 7 (fun y=>w e s 0 6 8 2 7 rfl x l c q y)
  (fun y=>b e 4 6 (fun A=>w e s 0 2 8 4 6 rfl z c i A x)
  (fun A=>w e s 0 4 6 1 7 rfl v A n u y)))
  (fun x=>w e s 0 4 7 1 6 rfl v t u n x)))))
  (fun r=>w e s 1 6 2 5 8 rfl n r p g j))
  (fun q=>w e s 2 5 8 3 7 rfl p g d h q)))
  (fun o=>w e s 1 5 8 3 6 rfl o g d f n)))
  (fun m=>b e 4 7 (fun n=>b e 4 6 (fun o=>b e 2 7 (fun p=>w e s 2 7 4 6 8 rfl p n o l c)
  (fun p=>b e 2 5 (fun q=>b e 5 7 (fun r=>w e s 2 5 7 4 8 rfl q r n i c)
  (fun r=>b e 1 5 (fun t=>b e 1 3 (fun u=>w e s 0 2 5 1 3 rfl z q t u a)
  (fun u=>w e s 1 3 7 5 8 rfl u h r g j))
  (fun t=>w e s 1 5 7 3 8 rfl t r h d j)))
  (fun q=>w e s 2 5 8 3 7 rfl q g d h p)))
  (fun o=>w e s 1 4 6 3 8 rfl m o f d j))
  (fun n=>w e s 1 4 7 3 8 rfl m n h d j)))
  (fun l=>b e 5 7 (fun m=>b e 1 7 (fun n=>b e 1 4 (fun o=>b e 2 7 (fun p=>w e s 1 4 8 2 7 rfl o i c p n)
  (fun p=>b e 2 6 (fun q=>b e 2 5 (fun r=>b e 4 7 (fun t=>w e s 2 5 7 4 8 rfl r m t i c)
  (fun t=>b e 4 6 (fun u=>b e 1 6 (fun v=>w e s 1 4 8 2 6 rfl o i c q v)
  (fun v=>b e 1 5 (fun x=>w e s 1 4 6 2 5 rfl o u q r x)
  (fun x=>w e s 1 5 8 3 6 rfl x g d f v)))
  (fun u=>w e s 3 7 4 6 8 rfl h t u l d)))
  (fun r=>w e s 2 5 8 3 7 rfl r g d h p))
  (fun q=>w e s 2 6 8 3 7 rfl q l d h p)))
  (fun o=>b e 4 7 (fun p=>b e 2 5 (fun q=>w e s 2 5 7 4 8 rfl q m p i c)
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>b e 2 4 (fun u=>b e 1 6 (fun v=>w e s 1 6 2 4 7 rfl v t u p n)
  (fun v=>b e 3 5 (fun x=>w e s 0 2 7 5 3 rfl z r m x a)
  (fun x=>w e s 1 6 3 5 8 rfl v f x g j)))
  (fun u=>w e s 1 4 2 5 8 rfl o u q g j))
  (fun t=>w e s 2 5 8 3 6 rfl q g d f t))
  (fun r=>w e s 2 5 8 3 7 rfl q g d h r)))
  (fun p=>w e s 1 4 7 3 8 rfl o p h d j)))
  (fun n=>w e s 1 7 3 6 8 rfl n h f l j))
  (fun m=>w e s 3 6 8 5 7 rfl f l g m h))))
  (fun i=>b e 4 7 (fun j=>b e 1 4 (fun l=>b e 1 5 (fun m=>b e 2 5 (fun n=>b e 2 7 (fun o=>w e s 1 4 7 2 5 rfl l j o n m)
  (fun o=>b e 2 4 (fun p=>b e 1 7 (fun q=>w e s 1 5 2 4 7 rfl m n p j q)
  (fun q=>b e 0 4 (fun r=>w e s 0 2 5 1 4 rfl z n m l r)
  (fun r=>b e 0 7 (fun t=>b e 0 6 (fun u=>b e 2 6 (fun v=>w e s 0 6 2 4 7 rfl u v p j t)
  (fun v=>b e 1 3 (fun x=>w e s 0 2 4 1 3 rfl z p l x a)
  (fun x=>w e s 1 3 6 2 7 rfl x f v o q)))
  (fun u=>w e s 0 4 8 3 6 rfl r i d f u))
  (fun t=>w e s 0 4 8 3 7 rfl r i d h t))))
  (fun p=>w e s 2 4 8 3 7 rfl p i d h o)))
  (fun n=>b e 2 7 (fun o=>b e 2 6 (fun p=>b e 1 8 (fun q=>w e s 1 4 7 2 8 rfl l j o c q)
  (fun q=>b e 1 6 (fun r=>w e s 1 4 7 2 6 rfl l j o p r)
  (fun r=>b e 3 5 (fun t=>b e 0 4 (fun u=>w e s 0 3 5 1 4 rfl a t m l u)
  (fun u=>b e 0 7 (fun v=>b e 0 6 (fun x=>b e 6 8 (fun y=>w e s 0 6 8 2 7 rfl x y c o v)
  (fun y=>b e 5 7 (fun A=>w e s 0 2 7 5 3 rfl z o A t a)
  (fun A=>w e s 3 6 8 5 7 rfl f y g A h)))
  (fun x=>w e s 0 4 8 1 6 rfl u i q r x))
  (fun v=>w e s 0 4 8 3 7 rfl u i d h v)))
  (fun t=>w e s 1 6 3 5 8 rfl r f t g q))))
  (fun p=>w e s 2 5 8 3 6 rfl n g d f p))
  (fun o=>w e s 2 5 8 3 7 rfl n g d h o)))
  (fun m=>b e 1 7 (fun n=>b e 1 6 (fun o=>b e 0 6 (fun p=>b e 0 7 (fun q=>w e s 0 6 1 4 7 rfl p o l j q)
  (fun q=>b e 0 5 (fun r=>b e 5 7 (fun t=>w e s 0 5 7 1 6 rfl r t n o p)
  (fun t=>b e 6 8 (fun u=>b e 2 7 (fun v=>w e s 0 2 7 1 6 rfl z v n o p)
  (fun v=>b e 2 5 (fun x=>w e s 0 5 2 8 6 rfl r x c u p)
  (fun x=>w e s 2 5 8 3 7 rfl x g d h v)))
  (fun u=>w e s 3 6 8 5 7 rfl f u g t h)))
  (fun r=>w e s 0 5 8 3 7 rfl r g d h q)))
  (fun p=>b e 0 5 (fun q=>b e 0 4 (fun r=>b e 5 7 (fun t=>w e s 0 4 1 7 5 rfl r l n t q)
  (fun t=>b e 6 8 (fun u=>b e 2 7 (fun v=>w e s 0 2 7 1 4 rfl z v n l r)
  (fun v=>b e 2 4 (fun x=>w e s 1 4 2 8 6 rfl l x c u o)
  (fun x=>w e s 2 4 8 3 7 rfl x i d h v)))
  (fun u=>w e s 3 6 8 5 7 rfl f u g t h)))
  (fun r=>w e s 0 4 8 3 6 rfl r i d f p))
  (fun q=>w e s 0 5 8 3 6 rfl q g d f p)))
  (fun o=>w e s 1 5 8 3 6 rfl m g d f o))
  (fun n=>w e s 1 5 8 3 7 rfl m g d h n)))
  (fun l=>b e 1 7 (fun m=>b e 1 6 (fun n=>b e 1 3 (fun o=>b e 0 4 (fun p=>w e s 0 3 1 7 4 rfl a o m j p)
  (fun p=>b e 0 6 (fun q=>b e 1 8 (fun r=>w e s 0 2 8 1 3 rfl z c r o a)
  (fun r=>b e 0 5 (fun t=>b e 5 7 (fun u=>w e s 0 3 1 7 5 rfl a o m u t)
  (fun u=>b e 6 8 (fun v=>b e 2 7 (fun x=>w e s 0 2 7 1 3 rfl z x m o a)
  (fun x=>b e 2 5 (fun y=>w e s 0 5 2 8 6 rfl t y c v q)
  (fun y=>w e s 2 5 8 3 7 rfl y g d h x)))
  (fun v=>w e s 3 6 8 5 7 rfl f v g u h)))
  (fun t=>w e s 0 4 1 8 5 rfl p l r g t)))
  (fun q=>w e s 0 4 8 3 6 rfl p i d f q)))
  (fun o=>b e 6 8 (fun p=>b e 2 7 (fun q=>w e s 1 6 8 2 7 rfl n p c q m)
  (fun q=>b e 2 5 (fun r=>b e 2 4 (fun t=>b e 1 8 (fun u=>w e s 1 7 4 2 8 rfl m j t c u)
  (fun u=>b e 5 7 (fun v=>b e 0 4 (fun x=>w e s 0 2 5 7 4 rfl z r v j x)
  (fun x=>b e 0 5 (fun y=>w e s 0 2 4 7 5 rfl z t j v y)
  (fun y=>w e s 0 4 1 8 5 rfl x l u g y)))
  (fun v=>w e s 1 3 7 5 8 rfl o h v g u)))
  (fun t=>w e s 1 3 7 2 4 rfl o h q t l))
  (fun r=>w e s 2 5 8 3 7 rfl r g d h q)))
  (fun p=>w e s 1 3 6 8 4 rfl o f p i l)))
  (fun n=>w e s 1 4 8 3 6 rfl l i d f n))
  (fun m=>w e s 1 4 8 3 7 rfl l i d h m)))
  (fun j=>b e 6 8 (fun l=>b e 3 5 (fun m=>b e 1 3 (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 3 rfl z c o n a)
  (fun o=>b e 1 4 (fun p=>b e 2 4 (fun q=>w e s 0 2 4 1 3 rfl z q p n a)
  (fun q=>b e 2 7 (fun r=>b e 5 7 (fun t=>w e s 0 2 7 5 3 rfl z r t m a)
  (fun t=>b e 1 5 (fun u=>b e 0 4 (fun v=>w e s 0 3 5 1 4 rfl a m u p v)
  (fun v=>b e 0 7 (fun x=>b e 0 6 (fun y=>w e s 0 6 8 2 7 rfl y l c r x)
  (fun y=>w e s 0 4 7 3 6 rfl v j h f y))
  (fun x=>w e s 0 4 8 3 7 rfl v i d h x)))
  (fun u=>w e s 1 5 7 3 8 rfl u t h d o)))
  (fun r=>w e s 2 4 8 3 7 rfl q i d h r)))
  (fun p=>w e s 1 4 7 3 8 rfl p j h d o)))
  (fun n=>b e 1 7 (fun o=>b e 1 8 (fun p=>b e 0 7 (fun q=>w e s 0 2 8 1 7 rfl z c p o q)
  (fun q=>b e 0 4 (fun r=>b e 4 6 (fun t=>w e s 0 2 8 6 4 rfl z c l t r)
  (fun t=>b e 1 6 (fun u=>b e 2 7 (fun v=>w e s 1 6 8 2 7 rfl u l c v o)
  (fun v=>b e 2 5 (fun x=>b e 2 4 (fun y=>w e s 0 3 5 2 4 rfl a m x y r)
  (fun y=>w e s 2 4 6 3 7 rfl y t f h v))
  (fun x=>w e s 2 5 8 3 7 rfl x g d h v)))
  (fun u=>w e s 1 3 7 4 6 rfl n h j t u)))
  (fun r=>w e s 0 4 8 3 7 rfl r i d h q)))
  (fun p=>w e s 1 3 7 4 8 rfl n h j i p))
  (fun o=>w e s 1 3 8 4 7 rfl n d i j o)))
  (fun m=>w e s 3 5 8 4 7 rfl m g i j h))
  (fun l=>w e s 3 6 8 4 7 rfl f l i j h))))))))
  (fun c=>b e 2 5 (fun d=>b e 2 6 (fun f=>b e 2 7 (fun g=>b e 2 4 (fun h=>b e 3 7 (fun i=>b e 0 6 (fun j=>w e s 0 3 7 2 6 rfl a i g f j)
  (fun j=>b e 0 5 (fun l=>w e s 0 3 7 2 5 rfl a i g d l)
  (fun l=>b e 0 4 (fun m=>w e s 0 3 7 2 4 rfl a i g h m)
  (fun m=>b e 5 7 (fun n=>w e s 0 2 5 7 3 rfl z d n i a)
  (fun n=>b e 4 7 (fun o=>w e s 0 2 4 7 3 rfl z h o i a)
  (fun o=>b e 4 6 (fun p=>b e 3 6 (fun q=>w e s 0 2 4 6 3 rfl z h p q a)
  (fun q=>b e 1 7 (fun r=>b e 1 4 (fun t=>w e s 1 4 6 2 7 rfl t p f g r)
  (fun t=>b e 1 3 (fun u=>w e s 0 2 7 1 3 rfl z g r u a)
  (fun u=>w e s 0 4 1 3 6 rfl m t u q j)))
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 1 5 2 4 6 rfl u d h p t)
  (fun u=>w e s 0 4 7 1 5 rfl m o r u l))
  (fun t=>w e s 0 4 7 1 6 rfl m o r t j))))
  (fun p=>w e s 0 5 7 4 6 rfl l n o p j)))))))
  (fun i=>b e 1 7 (fun j=>b e 1 3 (fun l=>w e s 0 2 7 1 3 rfl z g j l a)
  (fun l=>b e 1 6 (fun m=>b e 4 6 (fun n=>w e s 1 6 4 2 7 rfl m n h g j)
  (fun n=>b e 5 7 (fun o=>w e s 1 6 2 5 7 rfl m f d o j)
  (fun o=>b e 4 7 (fun p=>w e s 1 6 2 4 7 rfl m f h p j)
  (fun p=>b e 0 6 (fun q=>w e s 0 2 7 1 6 rfl z g j m q)
  (fun q=>b e 0 5 (fun r=>b e 3 6 (fun t=>w e s 0 3 6 2 5 rfl a t f d r)
  (fun t=>b e 3 5 (fun u=>b e 0 4 (fun v=>w e s 0 3 5 2 4 rfl a u d h v)
  (fun v=>w e s 0 4 7 3 6 rfl v p i t q))
  (fun u=>w e s 3 5 7 4 6 rfl u o p n t)))
  (fun r=>w e s 0 5 7 4 6 rfl r o p n q))))))
  (fun m=>b e 0 7 (fun n=>b e 3 6 (fun o=>w e s 0 3 6 2 7 rfl a o f g n)
  (fun o=>b e 3 5 (fun p=>w e s 0 3 5 2 7 rfl a p d g n)
  (fun p=>b e 1 5 (fun q=>w e s 0 2 5 1 7 rfl z d q j n)
  (fun q=>b e 1 4 (fun r=>w e s 0 2 4 1 7 rfl z h r j n)
  (fun r=>b e 4 7 (fun t=>b e 4 6 (fun u=>w e s 0 2 6 4 7 rfl z f u t n)
  (fun u=>w e s 1 4 6 3 5 rfl r u o p q))
  (fun t=>w e s 1 4 7 3 5 rfl r t i p q))))))
  (fun n=>b e 0 6 (fun o=>b e 3 5 (fun p=>w e s 0 3 5 2 6 rfl a p d f o)
  (fun p=>b e 5 8 (fun q=>b e 1 8 (fun r=>w e s 1 7 2 5 8 rfl j g d q r)
  (fun r=>b e 6 8 (fun t=>w e s 0 2 5 8 6 rfl z d q t o)
  (fun t=>b e 3 8 (fun u=>w e s 0 2 5 8 3 rfl z d q u a)
  (fun u=>b e 1 5 (fun v=>b e 4 7 (fun x=>w e s 1 5 2 4 7 rfl v d h x j)
  (fun x=>b e 4 6 (fun y=>b e 4 8 (fun A=>w e s 2 5 8 4 6 rfl d q A y f)
  (fun A=>w e s 1 3 7 4 8 rfl l i x A r))
  (fun y=>w e s 1 3 7 4 6 rfl l i x y m)))
  (fun v=>w e s 1 5 3 8 6 rfl v p u t m)))))
  (fun q=>b e 6 8 (fun r=>b e 1 8 (fun t=>w e s 1 7 2 6 8 rfl j g f r t)
  (fun t=>b e 5 7 (fun u=>b e 1 4 (fun v=>w e s 1 4 2 5 7 rfl v h d u j)
  (fun v=>b e 4 8 (fun x=>w e s 0 2 4 8 6 rfl z h x r o)
  (fun x=>w e s 1 3 5 8 4 rfl l p q x v)))
  (fun u=>w e s 1 3 7 5 8 rfl l i u q t)))
  (fun r=>w e s 1 3 5 8 6 rfl l p q r m))))
  (fun o=>w e s 0 6 1 3 7 rfl o m l i n)))))
  (fun j=>b e 3 6 (fun l=>b e 0 7 (fun m=>w e s 0 3 6 2 7 rfl a l f g m)
  (fun m=>b e 0 5 (fun n=>w e s 0 3 6 2 5 rfl a l f d n)
  (fun n=>b e 0 4 (fun o=>w e s 0 3 6 2 4 rfl a l f h o)
  (fun o=>b e 4 6 (fun p=>w e s 0 2 4 6 3 rfl z h p l a)
  (fun p=>b e 1 6 (fun q=>b e 1 3 (fun r=>w e s 0 2 6 1 3 rfl z f q r a)
  (fun r=>b e 3 5 (fun t=>b e 5 7 (fun u=>w e s 0 2 7 5 3 rfl z g u t a)
  (fun u=>b e 1 5 (fun v=>b e 1 4 (fun x=>b e 4 7 (fun y=>w e s 1 4 7 2 5 rfl x y g d v)
  (fun y=>b e 0 6 (fun A=>w e s 0 2 4 1 6 rfl z h x q A)
  (fun A=>w e s 0 5 7 4 6 rfl n u y p A)))
  (fun x=>w e s 0 4 1 3 7 rfl o x r i m))
  (fun v=>w e s 0 5 1 3 7 rfl n v r i m)))
  (fun t=>w e s 0 5 3 1 7 rfl n t r j m)))
  (fun q=>w e s 0 4 6 1 7 rfl o p q j m))))))
  (fun l=>b e 4 7 (fun m=>b e 5 7 (fun n=>b e 4 6 (fun o=>w e s 2 5 7 4 6 rfl d n m o f)
  (fun o=>b e 1 4 (fun p=>b e 1 6 (fun q=>w e s 1 4 7 2 6 rfl p m g f q)
  (fun q=>b e 1 5 (fun r=>w e s 1 4 2 7 5 rfl p h g n r)
  (fun r=>b e 0 4 (fun t=>w e s 0 2 5 7 4 rfl z d n m t)
  (fun t=>b e 0 5 (fun u=>w e s 0 2 4 7 5 rfl z h m n u)
  (fun u=>w e s 0 4 6 1 5 rfl t o q r u)))))
  (fun p=>w e s 1 4 6 3 7 rfl p o l i j)))
  (fun n=>b e 0 6 (fun o=>b e 0 7 (fun p=>w e s 0 6 2 4 7 rfl o f h m p)
  (fun p=>b e 0 4 (fun q=>w e s 0 4 7 2 6 rfl q m g f o)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 7 4 6 rfl z g m r o)
  (fun r=>w e s 0 4 6 3 7 rfl q r l i p))))
  (fun o=>b e 0 5 (fun p=>b e 0 7 (fun q=>w e s 0 5 2 4 7 rfl p d h m q)
  (fun q=>b e 1 3 (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 3 rfl z f t r a)
  (fun t=>b e 1 5 (fun u=>w e s 0 2 5 1 3 rfl z d u r a)
  (fun u=>w e s 0 6 1 5 7 rfl o t u n q)))
  (fun r=>w e s 0 6 3 1 7 rfl o l r j q)))
  (fun p=>w e s 0 5 7 3 6 rfl p n i l o))))
  (fun m=>b e 4 8 (fun n=>b e 3 8 (fun o=>w e s 0 2 4 8 3 rfl z h n o a)
  (fun o=>b e 5 8 (fun p=>b e 4 6 (fun q=>w e s 2 5 8 4 6 rfl d p n q f)
  (fun q=>b e 1 4 (fun r=>b e 1 3 (fun t=>w e s 0 2 4 1 3 rfl z h r t a)
  (fun t=>w e s 1 3 6 4 7 rfl t l q m j))
  (fun r=>w e s 1 4 6 3 7 rfl r q l i j)))
  (fun p=>b e 1 5 (fun q=>b e 1 8 (fun r=>w e s 1 5 2 4 8 rfl q d h n r)
  (fun r=>b e 1 4 (fun t=>b e 4 6 (fun u=>w e s 1 4 6 2 5 rfl t u f d q)
  (fun u=>b e 1 3 (fun v=>w e s 0 2 4 1 3 rfl z h t v a)
  (fun v=>w e s 1 3 6 4 7 rfl v l u m j)))
  (fun t=>w e s 1 4 7 3 8 rfl t m i o r)))
  (fun q=>w e s 1 5 8 3 7 rfl q p o i j))))
  (fun n=>b e 6 8 (fun o=>b e 3 8 (fun p=>w e s 0 2 6 8 3 rfl z f o p a)
  (fun p=>b e 1 4 (fun q=>b e 1 8 (fun r=>w e s 1 4 2 6 8 rfl q h f o r)
  (fun r=>b e 1 3 (fun t=>w e s 0 2 4 1 3 rfl z h q t a)
  (fun t=>w e s 1 3 7 4 8 rfl t i m n r)))
  (fun q=>w e s 1 4 8 3 7 rfl q n p i j)))
  (fun o=>w e s 3 6 8 4 7 rfl l o n m i)))))))
  (fun h=>b e 3 7 (fun i=>b e 0 6 (fun j=>w e s 0 3 7 2 6 rfl a i g f j)
  (fun j=>b e 0 5 (fun l=>w e s 0 3 7 2 5 rfl a i g d l)
  (fun l=>b e 5 7 (fun m=>w e s 0 2 5 7 3 rfl z d m i a)
  (fun m=>b e 5 8 (fun n=>b e 3 8 (fun o=>w e s 0 2 5 8 3 rfl z d n o a)
  (fun o=>b e 1 3 (fun p=>b e 1 6 (fun q=>w e s 0 2 6 1 3 rfl z f q p a)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 3 rfl z g r p a)
  (fun r=>w e s 0 5 7 1 6 rfl l m r q j)))
  (fun p=>b e 1 4 (fun q=>b e 1 7 (fun r=>b e 1 8 (fun t=>w e s 1 7 2 5 8 rfl r g d n t)
  (fun t=>b e 4 6 (fun u=>w e s 1 4 6 2 7 rfl q u f g r)
  (fun u=>b e 1 6 (fun v=>b e 4 7 (fun x=>w e s 1 4 7 2 6 rfl q x g f v)
  (fun x=>w e s 0 5 7 4 6 rfl l m x u j))
  (fun v=>w e s 1 6 4 2 8 rfl v u h c t))))
  (fun r=>b e 1 6 (fun t=>b e 1 8 (fun u=>w e s 1 6 2 5 8 rfl t f d n u)
  (fun u=>b e 4 7 (fun v=>w e s 1 4 7 2 6 rfl q v g f t)
  (fun v=>w e s 1 7 4 2 8 rfl r v h c u)))
  (fun t=>w e s 0 5 7 1 6 rfl l m r t j)))
  (fun q=>w e s 1 3 8 2 4 rfl p o c h q))))
  (fun n=>b e 4 7 (fun o=>b e 0 4 (fun p=>b e 1 4 (fun q=>b e 1 6 (fun r=>w e s 0 2 6 1 4 rfl z f r q p)
  (fun r=>b e 1 5 (fun t=>w e s 0 2 5 1 4 rfl z d t q p)
  (fun t=>b e 0 7 (fun u=>b e 1 8 (fun v=>b e 3 8 (fun x=>w e s 0 3 8 1 4 rfl a x v q p)
  (fun x=>b e 3 6 (fun y=>w e s 0 2 6 3 7 rfl z f y i u)
  (fun y=>w e s 0 5 8 3 6 rfl l n x y j)))
  (fun v=>w e s 0 5 8 1 6 rfl l n v r j))
  (fun u=>w e s 0 6 1 5 7 rfl j r t m u))))
  (fun q=>b e 1 5 (fun r=>b e 1 3 (fun t=>w e s 0 2 5 1 3 rfl z d r t a)
  (fun t=>b e 3 8 (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 3 rfl z f v u a)
  (fun v=>b e 0 7 (fun x=>b e 4 8 (fun y=>w e s 0 3 8 4 7 rfl a u y o x)
  (fun y=>b e 1 7 (fun A=>w e s 0 2 5 1 7 rfl z d r A x)
  (fun A=>w e s 1 4 8 5 7 rfl q y n m A)))
  (fun x=>w e s 0 6 8 5 7 rfl j v n m x)))
  (fun u=>w e s 1 3 8 2 4 rfl t u c h q)))
  (fun r=>w e s 1 4 2 8 5 rfl q h c n r)))
  (fun p=>w e s 0 4 2 8 5 rfl p h c n l))
  (fun o=>w e s 2 4 7 5 8 rfl h o m n c))))))
  (fun i=>b e 4 7 (fun j=>b e 0 4 (fun l=>b e 0 6 (fun m=>w e s 0 4 7 2 6 rfl l j g f m)
  (fun m=>b e 0 5 (fun n=>w e s 0 4 7 2 5 rfl l j g d n)
  (fun n=>b e 5 7 (fun o=>w e s 0 2 5 7 4 rfl z d o j l)
  (fun o=>b e 3 6 (fun p=>b e 0 7 (fun q=>w e s 0 3 6 2 7 rfl a p f g q)
  (fun q=>b e 1 3 (fun r=>b e 1 7 (fun t=>w e s 0 2 7 1 3 rfl z g t r a)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 3 rfl z f u r a)
  (fun u=>w e s 0 5 7 1 6 rfl n o t u m)))
  (fun r=>b e 1 6 (fun t=>b e 1 4 (fun u=>w e s 0 2 6 1 4 rfl z f t u l)
  (fun u=>b e 3 8 (fun v=>b e 5 8 (fun x=>w e s 0 2 5 8 3 rfl z d x v a)
  (fun x=>b e 6 8 (fun y=>w e s 0 2 6 8 3 rfl z f y v a)
  (fun y=>w e s 0 6 8 5 7 rfl m y x o q)))
  (fun v=>w e s 1 3 8 2 4 rfl r v c h u)))
  (fun t=>w e s 0 6 1 3 7 rfl m t r i q))))
  (fun p=>w e s 0 5 7 3 6 rfl n o i p m)))))
  (fun l=>b e 5 8 (fun m=>b e 4 8 (fun n=>w e s 2 5 8 4 7 rfl d m n j g)
  (fun n=>b e 3 8 (fun o=>w e s 0 2 5 8 3 rfl z d m o a)
  (fun o=>b e 0 7 (fun p=>b e 3 6 (fun q=>w e s 0 3 6 2 7 rfl a q f g p)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 6 4 7 rfl z f r j p)
  (fun r=>w e s 2 4 6 3 8 rfl h r q o c)))
  (fun p=>w e s 0 4 8 3 7 rfl l n o i p))))
  (fun m=>b e 0 5 (fun n=>b e 3 6 (fun o=>w e s 0 3 6 2 5 rfl a o f d n)
  (fun o=>b e 1 5 (fun p=>b e 1 4 (fun q=>w e s 1 4 7 2 5 rfl q j g d p)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 5 rfl z g r p n)
  (fun r=>b e 4 6 (fun t=>b e 5 7 (fun u=>w e s 2 5 7 4 6 rfl d u j t f)
  (fun u=>b e 6 8 (fun v=>b e 4 8 (fun x=>w e s 2 6 8 4 7 rfl f v x j g)
  (fun x=>w e s 1 4 8 5 7 rfl q x m u r))
  (fun v=>w e s 3 6 8 5 7 rfl o v m u i)))
  (fun t=>w e s 1 4 6 3 7 rfl q t o i r))))
  (fun p=>b e 1 4 (fun q=>b e 1 6 (fun r=>w e s 1 4 7 2 6 rfl q j g f r)
  (fun r=>b e 3 8 (fun t=>b e 5 7 (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 3 rfl z f v t a)
  (fun v=>b e 0 6 (fun x=>w e s 0 5 7 2 6 rfl n u g f x)
  (fun x=>w e s 0 4 2 8 6 rfl l h c v x)))
  (fun u=>w e s 1 5 7 3 6 rfl p u i o r))
  (fun t=>w e s 1 5 8 3 6 rfl p m t o r)))
  (fun q=>w e s 1 4 2 8 5 rfl q h c m p))))
  (fun n=>w e s 0 4 2 8 5 rfl l h c m n))))
  (fun j=>b e 3 8 (fun l=>b e 6 8 (fun m=>w e s 0 2 6 8 3 rfl z f m l a)
  (fun m=>b e 5 8 (fun n=>w e s 0 2 5 8 3 rfl z d n l a)
  (fun n=>b e 5 7 (fun o=>b e 3 5 (fun p=>w e s 0 2 7 5 3 rfl z g o p a)
  (fun p=>b e 4 8 (fun q=>b e 1 6 (fun r=>b e 1 5 (fun t=>w e s 1 5 7 2 6 rfl t o g f r)
  (fun t=>b e 1 4 (fun u=>b e 3 6 (fun v=>w e s 1 4 8 3 6 rfl u q l v r)
  (fun v=>b e 1 3 (fun x=>w e s 0 2 6 1 3 rfl z f r x a)
  (fun x=>w e s 1 3 6 8 5 rfl x v m n t)))
  (fun u=>w e s 1 4 2 8 5 rfl u h c n t)))
  (fun r=>b e 1 3 (fun t=>b e 1 7 (fun u=>w e s 0 2 7 1 3 rfl z g u t a)
  (fun u=>b e 1 8 (fun v=>b e 0 4 (fun x=>w e s 0 3 1 8 4 rfl a t v q x)
  (fun x=>b e 0 5 (fun y=>b e 0 6 (fun A=>w e s 0 5 7 2 6 rfl y o g f A)
  (fun A=>w e s 0 4 2 8 6 rfl x h c m A))
  (fun y=>w e s 0 4 2 8 5 rfl x h c n y)))
  (fun v=>w e s 1 7 3 5 8 rfl u i p n v)))
  (fun t=>w e s 1 3 5 8 6 rfl t p n m r)))
  (fun q=>w e s 3 5 8 4 7 rfl p n q j i)))
  (fun o=>w e s 2 4 7 5 8 rfl h j o n c))))
  (fun l=>w e s 2 4 7 3 8 rfl h j i l c)))))
  (fun g=>b e 2 4 (fun h=>b e 3 6 (fun i=>b e 0 5 (fun j=>w e s 0 3 6 2 5 rfl a i f d j)
  (fun j=>b e 0 4 (fun l=>w e s 0 3 6 2 4 rfl a i f h l)
  (fun l=>b e 4 6 (fun m=>w e s 0 2 4 6 3 rfl z h m i a)
  (fun m=>b e 0 7 (fun n=>b e 1 7 (fun o=>b e 1 6 (fun p=>w e s 0 2 6 1 7 rfl z f p o n)
  (fun p=>b e 1 5 (fun q=>w e s 0 2 5 1 7 rfl z d q o n)
  (fun q=>w e s 0 4 6 1 5 rfl l m p q j)))
  (fun o=>b e 3 8 (fun p=>b e 5 8 (fun q=>w e s 0 2 5 8 3 rfl z d q p a)
  (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 3 rfl z f r p a)
  (fun r=>w e s 0 4 6 8 5 rfl l m r q j)))
  (fun p=>b e 1 3 (fun q=>b e 1 5 (fun r=>w e s 0 2 5 1 3 rfl z d r q a)
  (fun r=>b e 1 4 (fun t=>w e s 0 2 4 1 3 rfl z h t q a)
  (fun t=>b e 0 6 (fun u=>b e 5 7 (fun v=>w e s 0 6 2 5 7 rfl u f d v n)
  (fun v=>w e s 0 4 1 7 5 rfl l t o v j))
  (fun u=>w e s 0 5 1 4 6 rfl j r t m u))))
  (fun q=>w e s 1 3 8 2 7 rfl q p c g o))))
  (fun n=>b e 4 8 (fun o=>b e 1 3 (fun p=>b e 1 5 (fun q=>w e s 0 2 5 1 3 rfl z d q p a)
  (fun q=>b e 1 6 (fun r=>w e s 0 2 6 1 3 rfl z f r p a)
  (fun r=>w e s 0 4 6 1 5 rfl l m r q j)))
  (fun p=>b e 3 7 (fun q=>b e 5 7 (fun r=>w e s 0 2 5 7 3 rfl z d r q a)
  (fun r=>b e 4 7 (fun t=>w e s 0 2 4 7 3 rfl z h t q a)
  (fun t=>b e 6 8 (fun u=>b e 0 6 (fun v=>w e s 0 2 4 8 6 rfl z h o u v)
  (fun v=>w e s 0 5 7 4 6 rfl j r t m v))
  (fun u=>w e s 2 7 4 6 8 rfl g t m u c))))
  (fun q=>b e 1 8 (fun r=>b e 1 6 (fun t=>w e s 1 6 2 4 8 rfl t f h o r)
  (fun t=>b e 1 5 (fun u=>w e s 1 5 2 4 8 rfl u d h o r)
  (fun u=>w e s 0 4 6 1 5 rfl l m t u j)))
  (fun r=>w e s 1 3 7 2 8 rfl p q g c r))))
  (fun o=>w e s 0 4 8 2 7 rfl l o c g n))))))
  (fun i=>b e 1 4 (fun j=>b e 1 3 (fun l=>w e s 0 2 4 1 3 rfl z h j l a)
  (fun l=>b e 1 5 (fun m=>b e 4 6 (fun n=>w e s 1 4 6 2 5 rfl j n f d m)
  (fun n=>b e 0 4 (fun o=>w e s 0 2 5 1 4 rfl z d m j o)
  (fun o=>b e 0 5 (fun p=>w e s 0 2 4 1 5 rfl z h j m p)
  (fun p=>b e 3 5 (fun q=>b e 0 6 (fun r=>w e s 0 3 5 2 6 rfl a q d f r)
  (fun r=>b e 1 7 (fun t=>b e 4 7 (fun u=>w e s 1 5 2 4 7 rfl m d h u t)
  (fun u=>b e 5 7 (fun v=>w e s 1 4 2 5 7 rfl j h d v t)
  (fun v=>w e s 0 5 7 4 6 rfl p v u n r)))
  (fun t=>b e 3 8 (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 3 rfl z f v u a)
  (fun v=>b e 4 7 (fun x=>b e 3 7 (fun y=>w e s 0 2 4 7 3 rfl z h x y a)
  (fun y=>w e s 2 7 3 6 8 rfl g y i v c))
  (fun x=>w e s 1 3 6 4 7 rfl l i n x t)))
  (fun u=>w e s 1 3 8 2 7 rfl l u c g t))))
  (fun q=>w e s 0 4 6 3 5 rfl o n i q p)))))
  (fun m=>b e 5 8 (fun n=>b e 1 8 (fun o=>w e s 1 4 2 5 8 rfl j h d n o)
  (fun o=>b e 5 7 (fun p=>b e 1 7 (fun q=>w e s 1 4 2 5 7 rfl j h d p q)
  (fun q=>b e 3 8 (fun r=>w e s 0 2 5 8 3 rfl z d n r a)
  (fun r=>w e s 1 3 8 2 7 rfl l r c g q)))
  (fun p=>w e s 1 5 7 2 8 rfl m p g c o)))
  (fun n=>b e 1 7 (fun o=>b e 5 7 (fun p=>w e s 1 4 2 5 7 rfl j h d p o)
  (fun p=>b e 1 8 (fun q=>b e 6 8 (fun r=>w e s 1 4 2 6 8 rfl j h f r q)
  (fun r=>w e s 1 3 6 8 5 rfl l i r n m))
  (fun q=>w e s 1 5 7 2 8 rfl m p g c q)))
  (fun o=>w e s 1 5 8 2 7 rfl m n c g o)))))
  (fun j=>b e 4 7 (fun l=>b e 3 7 (fun m=>w e s 0 2 4 7 3 rfl z h l m a)
  (fun m=>b e 6 8 (fun n=>b e 3 8 (fun o=>w e s 0 2 6 8 3 rfl z f n o a)
  (fun o=>b e 5 8 (fun p=>b e 4 6 (fun q=>w e s 2 4 6 8 5 rfl h q n p d)
  (fun q=>b e 1 8 (fun r=>b e 1 6 (fun t=>w e s 1 6 2 5 8 rfl t f d p r)
  (fun t=>b e 1 5 (fun u=>w e s 1 5 2 6 8 rfl u d f n r)
  (fun u=>b e 5 7 (fun v=>b e 4 8 (fun x=>b e 0 6 (fun y=>w e s 0 2 4 8 6 rfl z h x n y)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 4 7 5 rfl z h l v A)
  (fun A=>w e s 0 5 1 4 6 rfl A u j q y)))
  (fun x=>w e s 1 4 8 3 6 rfl j x o i t))
  (fun v=>w e s 1 5 7 3 6 rfl u v m i t))))
  (fun r=>w e s 1 4 6 3 8 rfl j q i o r)))
  (fun p=>b e 3 5 (fun q=>b e 0 6 (fun r=>w e s 0 3 5 2 6 rfl a q d f r)
  (fun r=>b e 0 5 (fun t=>b e 0 7 (fun u=>w e s 0 5 2 4 7 rfl t d h l u)
  (fun u=>b e 0 4 (fun v=>w e s 0 3 5 2 4 rfl a q d h v)
  (fun v=>b e 5 7 (fun x=>w e s 0 2 4 7 5 rfl z h l x t)
  (fun x=>b e 1 5 (fun y=>b e 1 3 (fun A=>w e s 0 2 5 1 3 rfl z d y A a)
  (fun A=>w e s 0 4 1 3 6 rfl v j A i r))
  (fun y=>w e s 0 4 1 5 7 rfl v j y x u)))))
  (fun t=>w e s 0 5 8 3 6 rfl t p o i r)))
  (fun q=>w e s 2 7 3 5 8 rfl g m q p c))))
  (fun n=>w e s 2 7 3 6 8 rfl g m i n c)))
  (fun l=>b e 1 8 (fun m=>b e 4 8 (fun n=>b e 1 6 (fun o=>w e s 1 6 2 4 8 rfl o f h n m)
  (fun o=>b e 1 5 (fun p=>w e s 1 5 2 4 8 rfl p d h n m)
  (fun p=>b e 3 7 (fun q=>b e 5 7 (fun r=>w e s 0 2 5 7 3 rfl z d r q a)
  (fun r=>b e 4 6 (fun t=>b e 5 8 (fun u=>w e s 2 5 8 4 6 rfl d u n t f)
  (fun u=>b e 3 8 (fun v=>w e s 0 2 4 8 3 rfl z h n v a)
  (fun v=>w e s 1 5 8 3 6 rfl p u v i o)))
  (fun t=>w e s 1 5 7 4 6 rfl p r l t o)))
  (fun q=>w e s 1 4 7 3 6 rfl j l q i o))))
  (fun n=>b e 1 7 (fun o=>b e 1 6 (fun p=>b e 5 8 (fun q=>w e s 1 6 2 5 8 rfl p f d q m)
  (fun q=>b e 5 7 (fun r=>w e s 1 6 2 5 7 rfl p f d r o)
  (fun r=>b e 0 7 (fun t=>w e s 0 2 6 1 7 rfl z f p o t)
  (fun t=>b e 0 5 (fun u=>b e 0 4 (fun v=>b e 4 6 (fun x=>w e s 0 4 6 2 5 rfl v x f d u)
  (fun x=>b e 3 5 (fun y=>w e s 0 3 5 2 4 rfl a y d h v)
  (fun y=>w e s 3 5 7 4 6 rfl y r l x i)))
  (fun v=>w e s 0 4 8 2 7 rfl v n c g t))
  (fun u=>w e s 0 5 8 2 7 rfl u q c g t)))))
  (fun p=>b e 3 8 (fun q=>b e 0 7 (fun r=>w e s 0 3 8 1 7 rfl a q m o r)
  (fun r=>b e 0 4 (fun t=>b e 6 8 (fun u=>w e s 0 2 6 8 3 rfl z f u q a)
  (fun u=>b e 4 6 (fun v=>b e 0 5 (fun x=>w e s 0 4 6 2 5 rfl t v f d x)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 3 rfl z d y q a)
  (fun y=>w e s 0 5 8 2 7 rfl x y c g r)))
  (fun v=>w e s 2 7 4 6 8 rfl g l v u c)))
  (fun t=>w e s 0 4 8 2 7 rfl t n c g r)))
  (fun q=>w e s 1 4 8 3 6 rfl j n q i p)))
  (fun o=>w e s 1 4 8 2 7 rfl j n c g o)))
  (fun m=>w e s 1 4 7 2 8 rfl j l g c m)))))
  (fun h=>b e 5 8 (fun i=>b e 3 8 (fun j=>w e s 0 2 5 8 3 rfl z d i j a)
  (fun j=>b e 1 6 (fun l=>b e 1 8 (fun m=>w e s 1 6 2 5 8 rfl l f d i m)
  (fun m=>b e 1 3 (fun n=>w e s 0 2 6 1 3 rfl z f l n a)
  (fun n=>b e 1 7 (fun o=>b e 5 7 (fun p=>w e s 1 6 2 5 7 rfl l f d p o)
  (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>b e 4 6 (fun t=>w e s 1 4 6 2 5 rfl r t f d q)
  (fun t=>b e 0 6 (fun u=>w e s 0 2 5 1 6 rfl z d q l u)
  (fun u=>b e 0 7 (fun v=>w e s 0 2 5 1 7 rfl z d q o v)
  (fun v=>w e s 0 6 4 2 7 rfl u t h g v))))
  (fun r=>w e s 1 3 8 2 4 rfl n j c h r))
  (fun q=>w e s 1 5 7 2 8 rfl q p g c m)))
  (fun o=>w e s 1 3 8 2 7 rfl n j c g o))))
  (fun l=>b e 6 8 (fun m=>b e 0 5 (fun n=>w e s 0 2 6 8 5 rfl z f m i n)
  (fun n=>b e 0 6 (fun o=>w e s 0 2 5 8 6 rfl z d i m o)
  (fun o=>b e 4 8 (fun p=>b e 4 6 (fun q=>w e s 2 5 8 4 6 rfl d i p q f)
  (fun q=>b e 3 6 (fun r=>b e 1 8 (fun t=>b e 1 7 (fun u=>b e 3 7 (fun v=>w e s 1 7 3 6 8 rfl u v r m t)
  (fun v=>b e 4 7 (fun x=>b e 1 5 (fun y=>w e s 1 5 2 6 8 rfl y d f m t)
  (fun y=>b e 1 4 (fun A=>b e 5 7 (fun B=>w e s 1 4 7 5 8 rfl A x B i t)
  (fun B=>b e 0 4 (fun C=>w e s 0 2 5 8 4 rfl z d i p C)
  (fun C=>w e s 0 4 2 7 5 rfl C h g B n)))
  (fun A=>w e s 0 5 1 4 6 rfl n y A q o)))
  (fun x=>w e s 2 4 7 3 8 rfl h x v j c)))
  (fun u=>w e s 1 6 4 2 7 rfl l q h g u))
  (fun t=>w e s 1 6 4 2 8 rfl l q h c t))
  (fun r=>w e s 2 4 6 3 8 rfl h q r j c)))
  (fun p=>b e 3 7 (fun q=>b e 5 7 (fun r=>w e s 0 2 5 7 3 rfl z d r q a)
  (fun r=>b e 3 5 (fun t=>b e 1 7 (fun u=>b e 1 8 (fun v=>w e s 1 7 3 5 8 rfl u q t i v)
  (fun v=>b e 4 6 (fun x=>b e 1 5 (fun y=>b e 1 4 (fun A=>w e s 1 4 6 2 5 rfl A x f d y)
  (fun A=>b e 1 3 (fun B=>w e s 0 2 5 1 3 rfl z d y B a)
  (fun B=>w e s 1 3 8 2 4 rfl B j c h A)))
  (fun y=>w e s 1 5 7 2 8 rfl y r g c v))
  (fun x=>w e s 1 6 4 2 8 rfl l x h c v)))
  (fun u=>w e s 0 5 7 1 6 rfl n r u l o))
  (fun t=>w e s 2 7 5 3 8 rfl g r t j c)))
  (fun q=>w e s 2 4 8 3 7 rfl h p j q g)))))
  (fun m=>b e 1 7 (fun n=>b e 1 4 (fun o=>b e 3 7 (fun p=>b e 0 4 (fun q=>w e s 0 3 7 1 4 rfl a p n o q)
  (fun q=>b e 0 6 (fun r=>b e 3 5 (fun t=>w e s 0 3 5 2 6 rfl a t d f r)
  (fun t=>b e 5 7 (fun u=>w e s 0 2 5 7 3 rfl z d u p a)
  (fun u=>w e s 2 7 5 3 8 rfl g u t j c)))
  (fun r=>w e s 0 4 2 8 6 rfl q h c m r)))
  (fun p=>b e 3 6 (fun q=>b e 4 8 (fun r=>b e 4 6 (fun t=>w e s 2 5 8 4 6 rfl d i r t f)
  (fun t=>b e 4 7 (fun u=>b e 1 8 (fun v=>b e 1 5 (fun x=>w e s 1 5 8 4 7 rfl x i r u n)
  (fun x=>b e 3 5 (fun y=>b e 5 7 (fun A=>w e s 1 4 7 5 8 rfl o u A i v)
  (fun A=>b e 0 5 (fun B=>w e s 0 2 6 3 5 rfl z f q y B)
  (fun B=>b e 0 4 (fun C=>w e s 0 2 5 8 4 rfl z d i r C)
  (fun C=>w e s 0 4 2 7 5 rfl C h g A B))))
  (fun y=>w e s 1 5 3 8 6 rfl x y j m l)))
  (fun v=>w e s 1 6 4 2 8 rfl l t h c v))
  (fun u=>w e s 2 4 7 3 8 rfl h u p j c)))
  (fun r=>w e s 2 4 8 3 7 rfl h r j p g))
  (fun q=>w e s 2 7 3 6 8 rfl g p q m c)))
  (fun o=>w e s 1 4 2 8 6 rfl o h c m l))
  (fun n=>w e s 1 6 8 2 7 rfl l m c g n)))))
  (fun i=>b e 1 5 (fun j=>b e 1 3 (fun l=>w e s 0 2 5 1 3 rfl z d j l a)
  (fun l=>b e 3 7 (fun m=>b e 5 7 (fun n=>w e s 0 2 5 7 3 rfl z d n m a)
  (fun n=>b e 4 8 (fun o=>b e 4 7 (fun p=>b e 3 8 (fun q=>b e 0 7 (fun r=>w e s 0 3 8 4 7 rfl a q o p r)
  (fun r=>b e 0 5 (fun t=>b e 1 7 (fun u=>w e s 0 3 7 1 5 rfl a m u j t)
  (fun u=>b e 3 6 (fun v=>w e s 0 3 6 2 5 rfl a v f d t)
  (fun v=>b e 0 6 (fun x=>b e 4 6 (fun y=>w e s 0 3 7 4 6 rfl a m p y x)
  (fun y=>b e 1 6 (fun A=>w e s 0 2 5 1 6 rfl z d j A x)
  (fun A=>w e s 1 6 4 2 7 rfl A y h g u)))
  (fun x=>w e s 0 6 3 1 7 rfl x v l u r))))
  (fun t=>w e s 0 5 8 2 7 rfl t i c g r)))
  (fun q=>b e 3 5 (fun r=>b e 1 4 (fun t=>w e s 1 4 7 3 5 rfl t p m r j)
  (fun t=>w e s 1 3 8 2 4 rfl l q c h t))
  (fun r=>w e s 2 7 5 3 8 rfl g n r q c)))
  (fun p=>w e s 2 4 7 5 8 rfl h p n i c))
  (fun o=>w e s 2 4 8 5 7 rfl h o i n g)))
  (fun m=>b e 3 5 (fun n=>b e 1 8 (fun o=>b e 6 8 (fun p=>w e s 1 5 2 6 8 rfl j d f p o)
  (fun p=>b e 3 6 (fun q=>b e 1 4 (fun r=>b e 0 5 (fun t=>w e s 0 2 6 3 5 rfl z f q n t)
  (fun t=>b e 0 4 (fun u=>w e s 0 2 5 1 4 rfl z d j r u)
  (fun u=>w e s 0 4 2 8 5 rfl u h c i t)))
  (fun r=>w e s 1 3 7 2 4 rfl l m g h r))
  (fun q=>w e s 2 7 3 6 8 rfl g m q p c)))
  (fun o=>w e s 1 3 7 2 8 rfl l m g c o))
  (fun n=>w e s 2 7 3 5 8 rfl g m n i c))))
  (fun j=>b e 1 7 (fun l=>b e 1 4 (fun m=>b e 5 7 (fun n=>b e 1 6 (fun o=>w e s 1 6 2 5 7 rfl o f d n l)
  (fun o=>b e 3 7 (fun p=>w e s 0 2 5 7 3 rfl z d n p a)
  (fun p=>b e 3 5 (fun q=>b e 0 6 (fun r=>w e s 0 3 5 2 6 rfl a q d f r)
  (fun r=>b e 0 5 (fun t=>b e 0 4 (fun u=>w e s 0 4 1 7 5 rfl u m l n t)
  (fun u=>b e 6 8 (fun v=>b e 3 8 (fun x=>w e s 0 2 6 8 3 rfl z f v x a)
  (fun x=>b e 3 6 (fun y=>w e s 0 2 6 3 5 rfl z f y q t)
  (fun y=>w e s 1 5 8 3 6 rfl j i x y o)))
  (fun v=>w e s 0 4 2 8 6 rfl u h c v r)))
  (fun t=>b e 0 7 (fun u=>b e 1 8 (fun v=>b e 3 8 (fun x=>w e s 0 3 8 1 7 rfl a x v l u)
  (fun x=>b e 4 7 (fun y=>b e 0 4 (fun A=>w e s 0 2 5 7 4 rfl z d n y A)
  (fun A=>w e s 0 4 2 8 5 rfl A h c i t))
  (fun y=>w e s 2 4 7 3 8 rfl h y p x c)))
  (fun v=>w e s 0 5 8 1 6 rfl t i v o r))
  (fun u=>w e s 0 5 8 2 7 rfl t i c g u))))
  (fun q=>w e s 2 7 3 5 8 rfl g p q i c))))
  (fun n=>b e 4 8 (fun o=>b e 4 7 (fun p=>b e 1 8 (fun q=>b e 0 4 (fun r=>b e 0 7 (fun t=>w e s 0 4 8 1 7 rfl r o q l t)
  (fun t=>b e 0 5 (fun u=>b e 4 6 (fun v=>w e s 0 4 6 2 5 rfl r v f d u)
  (fun v=>b e 0 6 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 4 rfl z f y m r)
  (fun y=>b e 6 8 (fun A=>w e s 0 2 6 8 4 rfl z f A o r)
  (fun A=>b e 3 8 (fun B=>w e s 0 3 8 1 4 rfl a B q m r)
  (fun B=>b e 3 5 (fun C=>w e s 0 3 5 2 6 rfl a C d f x)
  (fun C=>w e s 1 5 3 8 6 rfl j C B A y)))))
  (fun x=>w e s 0 6 4 2 7 rfl x v h g t)))
  (fun u=>w e s 0 5 8 2 7 rfl u i c g t)))
  (fun r=>b e 0 5 (fun t=>b e 3 6 (fun u=>w e s 0 3 6 2 5 rfl a u f d t)
  (fun u=>b e 3 8 (fun v=>b e 3 7 (fun x=>w e s 1 4 7 3 8 rfl m p x v q)
  (fun x=>b e 6 8 (fun y=>w e s 0 2 6 8 3 rfl z f y v a)
  (fun y=>w e s 2 7 3 6 8 rfl g x u y c)))
  (fun v=>b e 4 6 (fun x=>b e 6 8 (fun y=>w e s 1 7 4 6 8 rfl l p x y q)
  (fun y=>b e 1 6 (fun A=>b e 1 3 (fun B=>w e s 0 2 6 1 3 rfl z f A B a)
  (fun B=>w e s 1 3 6 8 5 rfl B u y i j))
  (fun A=>w e s 1 5 8 3 6 rfl j i v u A)))
  (fun x=>w e s 2 4 6 3 8 rfl h x u v c))))
  (fun t=>w e s 0 4 2 7 5 rfl r h g n t)))
  (fun q=>w e s 1 5 7 2 8 rfl j n g c q))
  (fun p=>w e s 2 4 7 5 8 rfl h p n i c))
  (fun o=>w e s 2 4 8 5 7 rfl h o i n g)))
  (fun m=>w e s 1 4 2 8 5 rfl m h c i j))
  (fun l=>w e s 1 5 8 2 7 rfl j i c g l))))))
  (fun f=>b e 2 7 (fun g=>b e 2 4 (fun h=>b e 3 7 (fun i=>b e 0 5 (fun j=>w e s 0 3 7 2 5 rfl a i g d j)
  (fun j=>b e 0 4 (fun l=>w e s 0 3 7 2 4 rfl a i g h l)
  (fun l=>b e 5 7 (fun m=>w e s 0 2 5 7 3 rfl z d m i a)
  (fun m=>b e 4 7 (fun n=>w e s 0 2 4 7 3 rfl z h n i a)
  (fun n=>b e 0 6 (fun o=>b e 3 6 (fun p=>w e s 0 2 7 3 6 rfl z g i p o)
  (fun p=>b e 1 7 (fun q=>b e 1 6 (fun r=>w e s 0 2 7 1 6 rfl z g q r o)
  (fun r=>b e 1 3 (fun t=>w e s 0 2 7 1 3 rfl z g q t a)
  (fun t=>b e 3 8 (fun u=>b e 5 8 (fun v=>w e s 0 2 5 8 3 rfl z d v u a)
  (fun v=>b e 4 8 (fun x=>w e s 0 2 4 8 3 rfl z h x u a)
  (fun x=>b e 1 4 (fun y=>b e 0 7 (fun A=>w e s 0 2 4 1 7 rfl z h y q A)
  (fun A=>w e s 0 4 8 5 7 rfl l x v m A))
  (fun y=>w e s 1 4 8 2 6 rfl y x c f r))))
  (fun u=>w e s 1 3 8 2 6 rfl t u c f r))))
  (fun q=>b e 1 5 (fun r=>b e 1 3 (fun t=>w e s 0 2 5 1 3 rfl z d r t a)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 5 1 6 rfl z d r u o)
  (fun u=>b e 3 5 (fun v=>b e 3 8 (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 3 rfl z d y x a)
  (fun y=>b e 4 8 (fun A=>w e s 0 2 4 8 3 rfl z h A x a)
  (fun A=>b e 0 7 (fun B=>w e s 0 2 5 3 7 rfl z d v i B)
  (fun B=>w e s 0 4 8 5 7 rfl l A y m B))))
  (fun x=>w e s 1 3 8 2 6 rfl t x c f u))
  (fun v=>w e s 1 6 3 5 7 rfl u p v m q))))
  (fun r=>w e s 0 4 7 1 5 rfl l n q r j))))
  (fun o=>b e 5 8 (fun p=>b e 3 8 (fun q=>w e s 0 2 5 8 3 rfl z d p q a)
  (fun q=>b e 4 6 (fun r=>b e 6 8 (fun t=>w e s 2 4 6 8 5 rfl h r t p d)
  (fun t=>b e 3 6 (fun u=>w e s 0 2 4 6 3 rfl z h r u a)
  (fun u=>b e 3 5 (fun v=>b e 0 7 (fun x=>w e s 0 2 5 3 7 rfl z d v i x)
  (fun x=>b e 1 3 (fun y=>b e 1 5 (fun A=>w e s 0 2 5 1 3 rfl z d A y a)
  (fun A=>b e 1 4 (fun B=>w e s 0 2 4 1 3 rfl z h B y a)
  (fun B=>w e s 0 4 1 5 7 rfl l B A m x)))
  (fun y=>b e 1 6 (fun A=>b e 1 7 (fun B=>w e s 1 6 4 2 7 rfl A r h g B)
  (fun B=>w e s 0 6 3 1 7 rfl o u y B x))
  (fun A=>w e s 1 3 8 2 6 rfl y q c f A))))
  (fun v=>w e s 0 5 3 8 6 rfl j v q t o))))
  (fun r=>w e s 0 5 7 4 6 rfl j m n r o)))
  (fun p=>w e s 0 5 8 2 6 rfl j p c f o)))))))
  (fun i=>b e 1 4 (fun j=>b e 1 3 (fun l=>w e s 0 2 4 1 3 rfl z h j l a)
  (fun l=>b e 1 5 (fun m=>b e 4 7 (fun n=>w e s 1 4 7 2 5 rfl j n g d m)
  (fun n=>b e 5 7 (fun o=>w e s 1 4 2 7 5 rfl j h g o m)
  (fun o=>b e 0 4 (fun p=>w e s 0 2 5 1 4 rfl z d m j p)
  (fun p=>b e 0 5 (fun q=>w e s 0 2 4 1 5 rfl z h j m q)
  (fun q=>b e 3 5 (fun r=>b e 0 7 (fun t=>w e s 0 3 5 2 7 rfl a r d g t)
  (fun t=>b e 0 6 (fun u=>b e 1 6 (fun v=>w e s 0 2 4 1 6 rfl z h j v u)
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 0 2 4 8 3 rfl z h y x a)
  (fun y=>b e 5 8 (fun A=>w e s 0 2 5 8 3 rfl z d A x a)
  (fun A=>w e s 0 4 8 5 7 rfl p y A o t)))
  (fun x=>w e s 1 3 8 2 6 rfl l x c f v)))
  (fun u=>b e 1 6 (fun v=>b e 4 6 (fun x=>w e s 1 5 2 4 6 rfl m d h x v)
  (fun x=>w e s 0 5 7 4 6 rfl q o n x u))
  (fun v=>w e s 0 6 1 3 7 rfl u v l i t))))
  (fun r=>w e s 0 4 7 3 5 rfl p n i r q))))))
  (fun m=>b e 5 8 (fun n=>b e 1 8 (fun o=>w e s 1 4 2 5 8 rfl j h d n o)
  (fun o=>b e 3 8 (fun p=>w e s 0 2 5 8 3 rfl z d n p a)
  (fun p=>b e 5 7 (fun q=>b e 4 8 (fun r=>w e s 2 4 8 5 7 rfl h r n q g)
  (fun r=>b e 4 7 (fun t=>b e 1 6 (fun u=>b e 0 4 (fun v=>w e s 0 2 5 7 4 rfl z d q t v)
  (fun v=>b e 0 6 (fun x=>w e s 0 2 4 1 6 rfl z h j u x)
  (fun x=>w e s 0 4 8 2 6 rfl v r c f x)))
  (fun u=>w e s 1 3 8 2 6 rfl l p c f u))
  (fun t=>w e s 1 3 7 4 8 rfl l i t r o)))
  (fun q=>w e s 1 5 7 3 8 rfl m q i p o))))
  (fun n=>b e 1 6 (fun o=>b e 0 6 (fun p=>w e s 0 2 4 1 6 rfl z h j o p)
  (fun p=>b e 3 6 (fun q=>b e 0 4 (fun r=>w e s 0 3 6 1 4 rfl a q o j r)
  (fun r=>b e 4 8 (fun t=>b e 3 8 (fun u=>w e s 0 2 4 8 3 rfl z h t u a)
  (fun u=>b e 1 7 (fun v=>b e 1 8 (fun x=>w e s 1 7 2 4 8 rfl v g h t x)
  (fun x=>b e 5 7 (fun y=>w e s 1 4 2 5 7 rfl j h d y v)
  (fun y=>w e s 1 3 7 5 8 rfl l i y n x)))
  (fun v=>w e s 1 5 8 3 7 rfl m n u i v)))
  (fun t=>w e s 0 4 8 2 6 rfl r t c f p)))
  (fun q=>b e 3 5 (fun r=>b e 0 7 (fun t=>w e s 0 3 5 2 7 rfl a r d g t)
  (fun t=>b e 1 7 (fun u=>b e 4 6 (fun v=>w e s 1 6 4 2 7 rfl o v h g u)
  (fun v=>b e 0 4 (fun x=>w e s 0 2 7 1 4 rfl z g u j x)
  (fun x=>w e s 0 4 6 3 7 rfl x v q i t)))
  (fun u=>w e s 0 6 3 1 7 rfl p q l u t)))
  (fun r=>w e s 2 6 3 5 8 rfl f q r n c))))
  (fun o=>w e s 1 5 8 2 6 rfl m n c f o)))))
  (fun j=>b e 4 8 (fun l=>b e 3 8 (fun m=>w e s 0 2 4 8 3 rfl z h l m a)
  (fun m=>b e 5 8 (fun n=>b e 4 7 (fun o=>w e s 2 5 8 4 7 rfl d n l o g)
  (fun o=>b e 5 7 (fun p=>w e s 2 4 8 5 7 rfl h l n p g)
  (fun p=>b e 1 8 (fun q=>b e 1 7 (fun r=>w e s 1 7 2 4 8 rfl r g h l q)
  (fun r=>b e 0 4 (fun t=>w e s 0 2 5 8 4 rfl z d n l t)
  (fun t=>b e 0 5 (fun u=>w e s 0 2 4 8 5 rfl z h l n u)
  (fun u=>w e s 0 4 1 7 5 rfl t j r p u))))
  (fun q=>w e s 1 4 7 3 8 rfl j o i m q))))
  (fun n=>b e 1 5 (fun o=>b e 1 8 (fun p=>w e s 1 5 2 4 8 rfl o d h l p)
  (fun p=>b e 4 6 (fun q=>b e 3 6 (fun r=>w e s 0 2 4 6 3 rfl z h q r a)
  (fun r=>b e 1 3 (fun t=>w e s 0 2 5 1 3 rfl z d o t a)
  (fun t=>w e s 1 3 6 2 8 rfl t r f c p)))
  (fun q=>w e s 1 4 6 2 8 rfl j q f c p)))
  (fun o=>b e 1 7 (fun p=>b e 1 8 (fun q=>w e s 1 7 2 4 8 rfl p g h l q)
  (fun q=>b e 1 6 (fun r=>b e 4 6 (fun t=>w e s 1 6 4 2 7 rfl r t h g p)
  (fun t=>w e s 1 4 6 2 8 rfl j t f c q))
  (fun r=>w e s 1 5 8 2 6 rfl o n c f r)))
  (fun p=>w e s 1 5 8 3 7 rfl o n m i p)))))
  (fun l=>b e 1 6 (fun m=>b e 1 7 (fun n=>b e 4 6 (fun o=>w e s 1 6 4 2 7 rfl m o h g n)
  (fun o=>b e 1 8 (fun p=>b e 5 8 (fun q=>w e s 1 7 2 5 8 rfl n g d q p)
  (fun q=>b e 0 6 (fun r=>w e s 0 2 7 1 6 rfl z g n m r)
  (fun r=>b e 0 5 (fun t=>b e 0 4 (fun u=>b e 4 7 (fun v=>w e s 0 4 7 2 5 rfl u v g d t)
  (fun v=>b e 3 5 (fun x=>w e s 0 3 5 2 4 rfl a x d h u)
  (fun x=>w e s 3 5 8 4 7 rfl x q l v i)))
  (fun u=>w e s 0 4 8 2 6 rfl u l c f r))
  (fun t=>w e s 0 5 8 2 6 rfl t q c f r))))
  (fun p=>w e s 1 4 6 2 8 rfl j o f c p)))
  (fun n=>b e 3 8 (fun o=>b e 5 8 (fun p=>w e s 0 2 5 8 3 rfl z d p o a)
  (fun p=>b e 5 7 (fun q=>b e 3 5 (fun r=>w e s 0 2 7 5 3 rfl z g q r a)
  (fun r=>b e 4 7 (fun t=>b e 1 8 (fun u=>b e 0 6 (fun v=>w e s 0 3 8 1 6 rfl a o u m v)
  (fun v=>b e 0 5 (fun x=>w e s 0 2 4 7 5 rfl z h t q x)
  (fun x=>w e s 0 5 8 2 6 rfl x p c f v)))
  (fun u=>w e s 1 7 3 5 8 rfl n i r p u))
  (fun t=>w e s 3 5 8 4 7 rfl r p l t i)))
  (fun q=>w e s 1 4 8 5 7 rfl j l p q n)))
  (fun o=>w e s 1 4 8 3 7 rfl j l o i n)))
  (fun m=>w e s 1 4 8 2 6 rfl j l c f m)))))
  (fun h=>b e 5 8 (fun i=>b e 3 8 (fun j=>w e s 0 2 5 8 3 rfl z d i j a)
  (fun j=>b e 1 3 (fun l=>b e 1 7 (fun m=>w e s 0 2 7 1 3 rfl z g m l a)
  (fun m=>b e 1 5 (fun n=>w e s 0 2 5 1 3 rfl z d n l a)
  (fun n=>b e 4 7 (fun o=>b e 4 8 (fun p=>w e s 2 5 8 4 7 rfl d i p o g)
  (fun p=>b e 3 6 (fun q=>b e 0 6 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 6 rfl z g t q r)
  (fun t=>b e 1 4 (fun u=>b e 0 4 (fun v=>w e s 0 4 1 3 6 rfl v u l q r)
  (fun v=>b e 0 7 (fun x=>w e s 0 3 1 4 7 rfl a l u o x)
  (fun x=>w e s 0 4 8 3 7 rfl v p j t x)))
  (fun u=>w e s 1 4 8 3 7 rfl u p j t m)))
  (fun r=>b e 0 4 (fun t=>b e 0 5 (fun u=>w e s 0 4 7 2 5 rfl t o g d u)
  (fun u=>b e 5 7 (fun v=>w e s 0 2 5 7 4 rfl z d v o t)
  (fun v=>b e 1 6 (fun x=>b e 1 4 (fun y=>w e s 0 3 6 1 4 rfl a q x y t)
  (fun y=>b e 4 6 (fun A=>w e s 0 3 1 6 4 rfl a l x A t)
  (fun A=>w e s 0 5 1 4 6 rfl u n y A r)))
  (fun x=>w e s 0 5 7 1 6 rfl u v m x r))))
  (fun t=>w e s 0 4 8 2 6 rfl t p c f r)))
  (fun q=>w e s 2 4 8 3 6 rfl h p j q f)))
  (fun o=>b e 3 7 (fun p=>b e 1 8 (fun q=>b e 1 6 (fun r=>b e 5 7 (fun t=>w e s 0 2 5 7 3 rfl z d t p a)
  (fun t=>b e 0 5 (fun u=>w e s 0 3 1 8 5 rfl a l q i u)
  (fun u=>b e 0 4 (fun v=>b e 4 8 (fun x=>w e s 0 2 5 8 4 rfl z d i x v)
  (fun x=>b e 3 5 (fun y=>b e 3 6 (fun A=>w e s 1 6 3 5 8 rfl r A y i q)
  (fun A=>w e s 2 4 8 3 6 rfl h x j A f))
  (fun y=>w e s 3 5 7 4 8 rfl y t o x j)))
  (fun v=>w e s 0 4 7 1 5 rfl v o m n u))))
  (fun r=>w e s 1 6 2 4 7 rfl r f h o m))
  (fun q=>w e s 1 7 4 2 8 rfl m o h c q))
  (fun p=>w e s 2 4 7 3 8 rfl h o p j c)))))
  (fun l=>b e 1 6 (fun m=>b e 1 4 (fun n=>b e 0 6 (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 6 rfl z g p m o)
  (fun p=>b e 1 5 (fun q=>w e s 0 2 5 1 6 rfl z d q m o)
  (fun q=>b e 4 7 (fun r=>b e 4 8 (fun t=>w e s 2 5 8 4 7 rfl d i t r g)
  (fun t=>b e 3 6 (fun u=>b e 3 7 (fun v=>w e s 0 2 7 3 6 rfl z g v u o)
  (fun v=>b e 0 7 (fun x=>w e s 0 6 1 4 7 rfl o m n r x)
  (fun x=>b e 0 5 (fun y=>b e 1 8 (fun A=>w e s 0 5 8 1 6 rfl y i A m o)
  (fun A=>b e 5 7 (fun B=>b e 0 4 (fun C=>w e s 0 2 5 7 4 rfl z d B r C)
  (fun C=>w e s 0 4 8 1 7 rfl C t A p x))
  (fun B=>w e s 1 5 7 3 8 rfl q B v j A)))
  (fun y=>w e s 0 5 1 3 7 rfl y q l v x))))
  (fun u=>w e s 2 4 8 3 6 rfl h t j u f)))
  (fun r=>b e 3 7 (fun t=>b e 4 8 (fun u=>b e 0 5 (fun v=>w e s 0 3 7 2 5 rfl a t g d v)
  (fun v=>b e 0 4 (fun x=>w e s 0 2 5 8 4 rfl z d i u x)
  (fun x=>w e s 0 4 7 1 5 rfl x r p q v)))
  (fun u=>w e s 1 3 8 4 7 rfl l j u r p))
  (fun t=>w e s 2 4 7 3 8 rfl h r t j c)))))
  (fun o=>b e 0 4 (fun p=>b e 3 6 (fun q=>w e s 0 3 6 1 4 rfl a q m n p)
  (fun q=>b e 4 8 (fun r=>w e s 0 2 5 8 4 rfl z d i r p)
  (fun r=>w e s 2 4 8 3 6 rfl h r j q f)))
  (fun p=>b e 4 8 (fun q=>b e 4 7 (fun r=>w e s 2 5 8 4 7 rfl d i q r g)
  (fun r=>b e 3 7 (fun t=>b e 0 7 (fun u=>b e 6 8 (fun v=>b e 0 5 (fun x=>w e s 0 3 7 2 5 rfl a t g d x)
  (fun x=>b e 5 7 (fun y=>w e s 0 2 5 7 3 rfl z d y t a)
  (fun y=>b e 4 6 (fun A=>b e 1 5 (fun B=>w e s 1 4 6 8 5 rfl n A v i B)
  (fun B=>b e 3 6 (fun C=>b e 1 7 (fun D=>w e s 0 3 6 1 7 rfl a C m D u)
  (fun D=>w e s 0 4 7 1 5 rfl p r D B x))
  (fun C=>w e s 0 5 1 3 6 rfl x B l C o)))
  (fun A=>w e s 0 5 7 4 6 rfl x y r A o))))
  (fun v=>w e s 0 4 2 8 6 rfl p h c v o))
  (fun u=>w e s 0 6 2 4 7 rfl o f h r u))
  (fun t=>w e s 2 4 7 3 8 rfl h r t j c)))
  (fun q=>w e s 0 4 8 2 6 rfl p q c f o))))
  (fun n=>w e s 1 3 8 2 4 rfl l j c h n))
  (fun m=>w e s 1 3 8 2 6 rfl l j c f m))))
  (fun i=>b e 1 5 (fun j=>b e 1 3 (fun l=>w e s 0 2 5 1 3 rfl z d j l a)
  (fun l=>b e 1 4 (fun m=>b e 4 7 (fun n=>w e s 1 4 7 2 5 rfl m n g d j)
  (fun n=>b e 5 7 (fun o=>b e 3 5 (fun p=>w e s 0 2 7 5 3 rfl z g o p a)
  (fun p=>b e 3 6 (fun q=>b e 3 7 (fun r=>w e s 0 2 5 7 3 rfl z d o r a)
  (fun r=>b e 4 8 (fun t=>b e 3 8 (fun u=>b e 1 6 (fun v=>w e s 1 4 8 3 6 rfl m t u q v)
  (fun v=>b e 1 7 (fun x=>b e 0 4 (fun y=>w e s 0 2 5 1 4 rfl z d j m y)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 7 1 5 rfl z g x j A)
  (fun A=>w e s 0 4 2 8 5 rfl y h c i A)))
  (fun x=>w e s 1 6 2 4 7 rfl v f h n x)))
  (fun u=>w e s 2 4 7 3 8 rfl h n r u c))
  (fun t=>w e s 3 5 8 4 7 rfl p i t n r)))
  (fun q=>w e s 2 6 3 5 8 rfl f q p i c)))
  (fun o=>w e s 2 4 7 5 8 rfl h n o i c)))
  (fun m=>b e 3 8 (fun n=>b e 3 6 (fun o=>b e 0 6 (fun p=>b e 3 7 (fun q=>w e s 0 2 7 3 6 rfl z g q o p)
  (fun q=>b e 3 5 (fun r=>w e s 0 2 5 3 6 rfl z d r o p)
  (fun r=>b e 4 8 (fun t=>b e 0 4 (fun u=>w e s 0 4 8 3 6 rfl u t n o p)
  (fun u=>b e 0 7 (fun v=>b e 4 7 (fun x=>w e s 0 3 8 4 7 rfl a n t x v)
  (fun x=>b e 1 6 (fun y=>w e s 0 2 5 1 6 rfl z d j y p)
  (fun y=>b e 1 7 (fun A=>w e s 0 2 5 1 7 rfl z d j A v)
  (fun A=>w e s 1 6 2 4 7 rfl y f h x A))))
  (fun v=>w e s 0 4 1 3 7 rfl u m l q v)))
  (fun t=>w e s 1 3 5 8 4 rfl l r i t m))))
  (fun p=>b e 0 5 (fun q=>b e 1 8 (fun r=>w e s 0 3 8 1 5 rfl a n r j q)
  (fun r=>b e 4 6 (fun t=>b e 6 8 (fun u=>b e 0 4 (fun v=>w e s 0 3 8 6 4 rfl a n u t v)
  (fun v=>b e 3 7 (fun x=>w e s 0 3 7 2 5 rfl a x g d q)
  (fun x=>b e 0 7 (fun y=>b e 4 7 (fun A=>w e s 0 3 6 4 7 rfl a o t A y)
  (fun A=>b e 1 7 (fun B=>w e s 0 2 5 1 7 rfl z d j B y)
  (fun B=>w e s 1 7 4 2 8 rfl B A h c r)))
  (fun y=>w e s 0 4 1 3 7 rfl v m l x y))))
  (fun u=>w e s 1 4 2 6 8 rfl m h f u r))
  (fun t=>w e s 1 4 6 2 8 rfl m t f c r)))
  (fun q=>w e s 0 5 8 2 6 rfl q i c f p)))
  (fun o=>w e s 1 3 6 2 4 rfl l o f h m))
  (fun n=>w e s 1 3 8 2 4 rfl l n c h m))))
  (fun j=>b e 1 6 (fun l=>b e 1 4 (fun m=>b e 0 6 (fun n=>b e 1 7 (fun o=>w e s 0 2 7 1 6 rfl z g o l n)
  (fun o=>b e 4 7 (fun p=>b e 0 7 (fun q=>w e s 0 6 1 4 7 rfl n l m p q)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 7 4 6 rfl z g p r n)
  (fun r=>b e 3 6 (fun t=>b e 3 7 (fun u=>w e s 0 2 7 3 6 rfl z g u t n)
  (fun u=>b e 3 8 (fun v=>b e 1 8 (fun x=>w e s 0 3 8 1 6 rfl a v x l n)
  (fun x=>b e 3 5 (fun y=>w e s 0 2 5 3 6 rfl z d y t n)
  (fun y=>w e s 1 7 3 5 8 rfl o u y i x)))
  (fun v=>w e s 1 5 8 3 7 rfl j i v u o)))
  (fun t=>b e 3 5 (fun u=>b e 3 8 (fun v=>b e 1 8 (fun x=>w e s 0 3 8 1 6 rfl a v x l n)
  (fun x=>b e 1 3 (fun y=>b e 0 5 (fun A=>w e s 0 5 3 1 6 rfl A u y l n)
  (fun A=>w e s 0 5 8 1 7 rfl A i x o q))
  (fun y=>w e s 1 3 6 2 8 rfl y t f c x)))
  (fun v=>w e s 2 4 6 3 8 rfl h r t v c))
  (fun u=>w e s 2 6 3 5 8 rfl f t u i c)))))
  (fun p=>b e 5 7 (fun q=>b e 1 8 (fun r=>b e 3 8 (fun t=>w e s 0 3 8 1 6 rfl a t r l n)
  (fun t=>b e 3 7 (fun u=>w e s 0 2 5 7 3 rfl z d q u a)
  (fun u=>w e s 1 5 8 3 7 rfl j i t u o)))
  (fun r=>w e s 1 7 4 2 8 rfl o p h c r))
  (fun q=>w e s 2 4 7 5 8 rfl h p q i c))))
  (fun n=>b e 0 5 (fun o=>b e 3 7 (fun p=>w e s 0 3 7 2 5 rfl a p g d o)
  (fun p=>b e 4 7 (fun q=>b e 0 4 (fun r=>w e s 0 4 7 2 5 rfl r q g d o)
  (fun r=>b e 4 8 (fun t=>b e 6 8 (fun u=>b e 1 7 (fun v=>w e s 1 6 8 4 7 rfl l u t q v)
  (fun v=>b e 3 8 (fun x=>b e 3 6 (fun y=>w e s 1 4 8 3 6 rfl m t x y l)
  (fun y=>b e 3 5 (fun A=>b e 0 7 (fun B=>w e s 0 3 5 2 7 rfl a A d g B)
  (fun B=>b e 1 3 (fun C=>b e 4 6 (fun D=>w e s 1 3 8 4 6 rfl C x t D l)
  (fun D=>w e s 0 4 6 3 7 rfl r D y p B))
  (fun C=>w e s 0 6 3 1 7 rfl n y C v B)))
  (fun A=>w e s 2 6 3 5 8 rfl f y A i c)))
  (fun x=>w e s 1 5 8 3 7 rfl j i x p v)))
  (fun u=>w e s 0 4 2 8 6 rfl r h c u n))
  (fun t=>w e s 0 4 8 2 6 rfl r t c f n)))
  (fun q=>b e 5 7 (fun r=>b e 3 8 (fun t=>b e 3 6 (fun u=>b e 4 8 (fun v=>w e s 1 4 8 3 6 rfl m v t u l)
  (fun v=>b e 3 5 (fun x=>w e s 0 2 7 5 3 rfl z g r x a)
  (fun x=>w e s 3 5 8 4 7 rfl x i v q p)))
  (fun u=>w e s 2 4 7 3 6 rfl h q p u f))
  (fun t=>w e s 2 4 7 3 8 rfl h q p t c))
  (fun r=>w e s 2 4 7 5 8 rfl h q r i c))))
  (fun o=>w e s 0 5 8 2 6 rfl o i c f n)))
  (fun m=>w e s 1 4 2 8 5 rfl m h c i j))
  (fun l=>w e s 1 5 8 2 6 rfl j i c f l)))))
  (fun g=>b e 2 4 (fun h=>b e 1 4 (fun i=>b e 1 3 (fun j=>w e s 0 2 4 1 3 rfl z h i j a)
  (fun j=>b e 5 8 (fun l=>b e 1 8 (fun m=>w e s 1 4 2 5 8 rfl i h d l m)
  (fun m=>b e 3 7 (fun n=>b e 3 8 (fun o=>w e s 0 2 5 8 3 rfl z d l o a)
  (fun o=>b e 5 7 (fun p=>w e s 0 2 5 7 3 rfl z d p n a)
  (fun p=>b e 1 5 (fun q=>b e 1 6 (fun r=>b e 0 6 (fun t=>w e s 0 2 4 1 6 rfl z h i r t)
  (fun t=>b e 0 5 (fun u=>w e s 0 2 4 1 5 rfl z h i q u)
  (fun u=>w e s 0 5 7 2 6 rfl u p g f t)))
  (fun r=>w e s 1 3 8 2 6 rfl j o c f r))
  (fun q=>w e s 1 5 7 2 8 rfl q p g c m))))
  (fun n=>w e s 1 3 7 2 8 rfl j n g c m)))
  (fun l=>b e 1 5 (fun m=>b e 0 5 (fun n=>w e s 0 2 4 1 5 rfl z h i m n)
  (fun n=>b e 0 7 (fun o=>b e 0 6 (fun p=>b e 1 7 (fun q=>w e s 0 2 4 1 7 rfl z h i q o)
  (fun q=>b e 3 8 (fun r=>b e 3 6 (fun t=>b e 3 5 (fun u=>w e s 0 2 5 3 6 rfl z d u t p)
  (fun u=>b e 3 7 (fun v=>b e 6 8 (fun x=>w e s 0 6 8 3 7 rfl p x r v o)
  (fun x=>b e 5 7 (fun y=>w e s 0 2 5 7 3 rfl z d y v a)
  (fun y=>w e s 2 6 8 5 7 rfl f x l y g)))
  (fun v=>w e s 2 7 3 5 8 rfl g v u l c)))
  (fun t=>w e s 1 3 6 2 7 rfl j t f g q))
  (fun r=>w e s 1 3 8 2 7 rfl j r c g q)))
  (fun p=>w e s 0 5 8 2 6 rfl n l c f p))
  (fun o=>w e s 0 5 8 2 7 rfl n l c g o)))
  (fun m=>b e 1 7 (fun n=>b e 1 6 (fun o=>b e 5 7 (fun p=>w e s 1 4 2 5 7 rfl i h d p n)
  (fun p=>b e 6 8 (fun q=>b e 1 8 (fun r=>b e 0 6 (fun t=>w e s 0 2 4 1 6 rfl z h i o t)
  (fun t=>b e 0 4 (fun u=>b e 3 8 (fun v=>w e s 0 3 8 1 4 rfl a v r i u)
  (fun v=>b e 3 5 (fun x=>w e s 0 3 5 2 4 rfl a x d h u)
  (fun x=>w e s 2 7 5 3 8 rfl g p x v c)))
  (fun u=>b e 4 8 (fun v=>b e 4 7 (fun x=>w e s 1 6 8 4 7 rfl o q v x n)
  (fun x=>w e s 0 4 7 2 6 rfl u x g f t))
  (fun v=>w e s 0 4 8 2 6 rfl u v c f t))))
  (fun r=>w e s 1 5 7 2 8 rfl m p g c r))
  (fun q=>w e s 2 6 8 5 7 rfl f q l p g)))
  (fun o=>w e s 1 5 8 2 6 rfl m l c f o))
  (fun n=>w e s 1 5 8 2 7 rfl m l c g n)))))
  (fun i=>b e 4 7 (fun j=>b e 3 7 (fun l=>w e s 0 2 4 7 3 rfl z h j l a)
  (fun l=>b e 1 7 (fun m=>b e 1 5 (fun n=>w e s 1 5 2 4 7 rfl n d h j m)
  (fun n=>b e 5 8 (fun o=>b e 3 8 (fun p=>w e s 0 2 5 8 3 rfl z d o p a)
  (fun p=>b e 6 8 (fun q=>b e 4 6 (fun r=>w e s 2 4 6 8 5 rfl h r q o d)
  (fun r=>b e 0 6 (fun t=>w e s 0 2 5 8 6 rfl z d o q t)
  (fun t=>b e 0 5 (fun u=>b e 0 7 (fun v=>w e s 0 5 2 4 7 rfl u d h j v)
  (fun v=>b e 0 4 (fun x=>b e 3 6 (fun y=>w e s 0 3 6 8 5 rfl a y q o u)
  (fun y=>b e 3 5 (fun A=>w e s 0 3 5 2 4 rfl a A d h x)
  (fun A=>w e s 1 4 6 3 5 rfl i r y A n)))
  (fun x=>w e s 0 4 6 2 7 rfl x r f g v)))
  (fun u=>w e s 0 5 1 4 6 rfl u n i r t))))
  (fun q=>w e s 2 6 8 3 7 rfl f q p l g)))
  (fun o=>b e 3 5 (fun p=>b e 1 6 (fun q=>b e 0 4 (fun r=>w e s 0 3 5 2 4 rfl a p d h r)
  (fun r=>b e 0 7 (fun t=>b e 0 5 (fun u=>w e s 0 5 2 4 7 rfl u d h j t)
  (fun u=>b e 0 6 (fun v=>b e 1 8 (fun x=>b e 6 8 (fun y=>w e s 0 6 8 1 7 rfl v y x m t)
  (fun y=>b e 3 6 (fun A=>w e s 0 2 5 3 6 rfl z d p A v)
  (fun A=>w e s 2 7 3 6 8 rfl g l A y c)))
  (fun x=>w e s 0 4 1 8 5 rfl r i x o u))
  (fun v=>w e s 0 5 8 2 6 rfl u o c f v)))
  (fun t=>b e 4 8 (fun u=>b e 3 8 (fun v=>w e s 0 2 4 8 3 rfl z h u v a)
  (fun v=>b e 6 8 (fun x=>w e s 1 6 8 4 7 rfl q x u j m)
  (fun x=>w e s 2 6 8 3 7 rfl f x v l g)))
  (fun u=>w e s 0 4 8 2 7 rfl r u c g t))))
  (fun q=>w e s 1 5 8 2 6 rfl n o c f q))
  (fun p=>w e s 2 7 3 5 8 rfl g l p o c))))
  (fun m=>b e 4 8 (fun n=>b e 4 6 (fun o=>b e 3 8 (fun p=>w e s 0 2 4 8 3 rfl z h n p a)
  (fun p=>b e 6 8 (fun q=>b e 5 8 (fun r=>w e s 2 4 6 8 5 rfl h o q r d)
  (fun r=>b e 3 6 (fun t=>w e s 0 2 4 6 3 rfl z h o t a)
  (fun t=>b e 1 5 (fun u=>b e 1 3 (fun v=>w e s 0 2 5 1 3 rfl z d u v a)
  (fun v=>w e s 1 3 6 2 7 rfl v t f g m))
  (fun u=>w e s 1 5 8 2 7 rfl u r c g m))))
  (fun q=>w e s 2 6 8 3 7 rfl f q p l g)))
  (fun o=>w e s 1 4 6 2 7 rfl i o f g m))
  (fun n=>w e s 1 4 8 2 7 rfl i n c g m))))
  (fun j=>b e 1 8 (fun l=>b e 1 6 (fun m=>b e 0 6 (fun n=>b e 3 8 (fun o=>w e s 0 3 8 1 6 rfl a o l m n)
  (fun o=>b e 1 5 (fun p=>w e s 0 2 5 1 6 rfl z d p m n)
  (fun p=>b e 5 8 (fun q=>b e 0 5 (fun r=>w e s 0 5 8 1 6 rfl r q l m n)
  (fun r=>b e 0 7 (fun t=>b e 6 8 (fun u=>w e s 0 2 5 8 6 rfl z d q u n)
  (fun u=>b e 3 7 (fun v=>b e 1 3 (fun x=>w e s 0 6 1 3 7 rfl n m x v t)
  (fun x=>b e 1 7 (fun y=>w e s 0 3 7 1 6 rfl a v y m n)
  (fun y=>w e s 1 3 8 2 7 rfl x o c g y)))
  (fun v=>w e s 2 6 8 3 7 rfl f u o v g)))
  (fun t=>w e s 0 5 1 4 7 rfl r p i j t)))
  (fun q=>b e 1 7 (fun r=>b e 3 7 (fun t=>w e s 0 3 7 1 6 rfl a t r m n)
  (fun t=>b e 3 5 (fun u=>b e 6 8 (fun v=>b e 0 7 (fun x=>w e s 0 6 8 1 7 rfl n v l r x)
  (fun x=>b e 1 3 (fun y=>w e s 0 3 1 8 6 rfl a y l v n)
  (fun y=>b e 0 4 (fun A=>w e s 0 3 5 2 4 rfl a u d h A)
  (fun A=>w e s 0 4 1 3 7 rfl A i y t x))))
  (fun v=>w e s 2 6 8 3 7 rfl f v o t g))
  (fun u=>w e s 1 4 7 3 5 rfl i j t u p)))
  (fun r=>w e s 1 5 8 2 7 rfl p q c g r)))))
  (fun n=>b e 0 4 (fun o=>b e 3 5 (fun p=>w e s 0 3 5 2 4 rfl a p d h o)
  (fun p=>b e 5 8 (fun q=>b e 4 8 (fun r=>w e s 0 2 5 8 4 rfl z d q r o)
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>w e s 2 4 6 8 5 rfl h u t q d)
  (fun u=>b e 1 7 (fun v=>b e 5 7 (fun x=>w e s 1 6 8 5 7 rfl m t q x v)
  (fun x=>b e 3 8 (fun y=>w e s 0 2 5 8 3 rfl z d q y a)
  (fun y=>w e s 2 7 5 3 8 rfl g x p y c)))
  (fun v=>w e s 1 4 6 2 7 rfl i u f g v)))
  (fun t=>w e s 2 6 8 4 7 rfl f t r j g)))
  (fun q=>b e 3 7 (fun r=>b e 3 6 (fun t=>b e 0 5 (fun u=>b e 1 5 (fun v=>w e s 0 3 6 1 5 rfl a t m v u)
  (fun v=>b e 1 7 (fun x=>b e 6 8 (fun y=>w e s 1 7 3 6 8 rfl x r t y l)
  (fun y=>b e 4 6 (fun A=>w e s 0 2 4 6 3 rfl z h A t a)
  (fun A=>w e s 1 4 6 8 5 rfl i A y q v)))
  (fun x=>w e s 1 5 8 2 7 rfl v q c g x)))
  (fun u=>w e s 0 5 8 2 6 rfl u q c f n))
  (fun t=>w e s 2 6 3 5 8 rfl f t p q c))
  (fun r=>w e s 2 7 3 5 8 rfl g r p q c))))
  (fun o=>w e s 0 4 7 2 6 rfl o j g f n)))
  (fun m=>w e s 1 4 7 2 6 rfl i j g f m))
  (fun l=>w e s 1 4 7 2 8 rfl i j g c l))))
  (fun h=>b e 5 8 (fun i=>b e 3 8 (fun j=>w e s 0 2 5 8 3 rfl z d i j a)
  (fun j=>b e 4 8 (fun l=>b e 0 4 (fun m=>w e s 0 2 5 8 4 rfl z d i l m)
  (fun m=>b e 1 3 (fun n=>b e 1 5 (fun o=>w e s 0 2 5 1 3 rfl z d o n a)
  (fun o=>b e 6 8 (fun p=>b e 0 6 (fun q=>w e s 0 2 5 8 6 rfl z d i p q)
  (fun q=>b e 4 7 (fun r=>b e 5 7 (fun t=>b e 4 6 (fun u=>w e s 4 6 8 5 7 rfl u p i t r)
  (fun u=>b e 3 6 (fun v=>b e 1 4 (fun x=>w e s 1 3 6 8 4 rfl n v p l x)
  (fun x=>b e 1 7 (fun y=>b e 1 6 (fun A=>w e s 1 6 8 4 7 rfl A p l r y)
  (fun A=>b e 0 5 (fun B=>w e s 0 3 1 7 5 rfl a n y t B)
  (fun B=>w e s 0 4 6 1 5 rfl m u A o B)))
  (fun y=>w e s 1 4 6 2 7 rfl x u f g y)))
  (fun v=>w e s 2 4 6 3 8 rfl h u v j c)))
  (fun t=>b e 3 5 (fun u=>b e 1 6 (fun v=>w e s 1 3 5 8 6 rfl n u i p v)
  (fun v=>w e s 1 5 7 2 6 rfl o t g f v))
  (fun u=>w e s 2 7 5 3 8 rfl g t u j c)))
  (fun r=>w e s 0 4 7 2 6 rfl m r g f q)))
  (fun p=>b e 3 7 (fun q=>b e 0 6 (fun r=>b e 5 7 (fun t=>w e s 0 2 5 7 3 rfl z d t q a)
  (fun t=>b e 3 5 (fun u=>b e 4 7 (fun v=>w e s 3 5 8 4 7 rfl u i l v q)
  (fun v=>b e 4 6 (fun x=>b e 1 4 (fun y=>w e s 0 3 1 4 6 rfl a n y x r)
  (fun y=>w e s 1 4 2 7 5 rfl y h g t o))
  (fun x=>w e s 2 7 4 6 8 rfl g v x p c)))
  (fun u=>w e s 2 7 5 3 8 rfl g t u j c)))
  (fun r=>w e s 0 4 2 8 6 rfl m h c p r))
  (fun q=>w e s 2 6 8 3 7 rfl f p j q g))))
  (fun n=>b e 1 7 (fun o=>b e 1 6 (fun p=>b e 1 4 (fun q=>b e 5 7 (fun r=>w e s 1 4 8 5 7 rfl q l i r o)
  (fun r=>b e 3 5 (fun t=>b e 0 5 (fun u=>b e 0 6 (fun v=>b e 4 6 (fun x=>w e s 0 5 8 4 6 rfl u i l x v)
  (fun x=>b e 3 6 (fun y=>w e s 0 2 5 3 6 rfl z d t y v)
  (fun y=>w e s 2 4 6 3 8 rfl h x y j c)))
  (fun v=>b e 4 7 (fun x=>b e 6 8 (fun y=>w e s 1 6 8 4 7 rfl p y l x o)
  (fun y=>w e s 0 4 2 8 6 rfl m h c y v))
  (fun x=>w e s 0 4 7 2 6 rfl m x g f v)))
  (fun u=>w e s 0 4 2 7 5 rfl m h g r u))
  (fun t=>w e s 2 7 5 3 8 rfl g r t j c)))
  (fun q=>w e s 1 3 8 2 4 rfl n j c h q))
  (fun p=>w e s 1 3 8 2 6 rfl n j c f p))
  (fun o=>w e s 1 3 8 2 7 rfl n j c g o))))
  (fun l=>b e 3 7 (fun m=>b e 3 6 (fun n=>b e 5 7 (fun o=>w e s 0 2 5 7 3 rfl z d o m a)
  (fun o=>b e 3 5 (fun p=>b e 0 7 (fun q=>w e s 0 2 5 3 7 rfl z d p m q)
  (fun q=>b e 0 6 (fun r=>w e s 0 2 5 3 6 rfl z d p n r)
  (fun r=>b e 6 8 (fun t=>b e 0 5 (fun u=>w e s 0 3 6 8 5 rfl a n t i u)
  (fun u=>w e s 0 5 7 2 6 rfl u o g f r))
  (fun t=>w e s 0 6 8 2 7 rfl r t c g q))))
  (fun p=>w e s 2 7 5 3 8 rfl g o p j c)))
  (fun n=>w e s 2 4 8 3 6 rfl h l j n f))
  (fun m=>w e s 2 4 8 3 7 rfl h l j m g))))
  (fun i=>b e 1 4 (fun j=>b e 0 4 (fun l=>b e 1 5 (fun m=>w e s 0 2 5 1 4 rfl z d m j l)
  (fun m=>b e 1 7 (fun n=>b e 1 6 (fun o=>b e 3 7 (fun p=>w e s 0 3 7 1 4 rfl a p n j l)
  (fun p=>b e 3 6 (fun q=>w e s 0 3 6 1 4 rfl a q o j l)
  (fun q=>b e 6 8 (fun r=>b e 4 7 (fun t=>b e 4 6 (fun u=>b e 1 8 (fun v=>w e s 1 7 4 6 8 rfl n t u r v)
  (fun v=>b e 5 7 (fun x=>w e s 0 2 5 7 4 rfl z d x t l)
  (fun x=>w e s 1 5 7 2 8 rfl m x g c v)))
  (fun u=>w e s 2 4 6 3 7 rfl h u q p g))
  (fun t=>w e s 2 4 7 3 6 rfl h t p q f))
  (fun r=>w e s 2 7 3 6 8 rfl g p q r c))))
  (fun o=>w e s 1 5 8 2 6 rfl m i c f o))
  (fun n=>w e s 1 5 8 2 7 rfl m i c g n)))
  (fun l=>b e 0 5 (fun m=>b e 3 7 (fun n=>b e 5 7 (fun o=>w e s 0 2 5 7 3 rfl z d o n a)
  (fun o=>b e 6 8 (fun p=>b e 4 8 (fun q=>b e 4 7 (fun r=>b e 3 6 (fun t=>w e s 3 6 8 4 7 rfl t p q r n)
  (fun t=>b e 3 5 (fun u=>b e 1 5 (fun v=>w e s 1 4 7 3 5 rfl j r n u v)
  (fun v=>b e 1 7 (fun x=>b e 1 6 (fun y=>w e s 1 6 8 4 7 rfl y p q r x)
  (fun y=>w e s 1 5 7 2 6 rfl v o g f y))
  (fun x=>w e s 1 5 8 2 7 rfl v i c g x)))
  (fun u=>w e s 2 6 3 5 7 rfl f t u o g)))
  (fun r=>w e s 2 4 7 5 8 rfl h r o i c))
  (fun q=>w e s 2 4 8 5 7 rfl h q i o g))
  (fun p=>w e s 2 6 8 5 7 rfl f p i o g)))
  (fun n=>b e 3 5 (fun o=>b e 0 6 (fun p=>b e 3 6 (fun q=>w e s 0 2 5 3 6 rfl z d o q p)
  (fun q=>b e 6 8 (fun r=>b e 4 7 (fun t=>b e 4 6 (fun u=>b e 5 7 (fun v=>w e s 0 5 7 4 6 rfl m v t u p)
  (fun v=>b e 1 5 (fun x=>w e s 0 5 1 4 6 rfl m x j u p)
  (fun x=>b e 1 7 (fun y=>b e 1 8 (fun A=>w e s 1 7 4 6 8 rfl y t u r A)
  (fun A=>w e s 1 5 7 2 8 rfl x v g c A))
  (fun y=>w e s 1 5 8 2 7 rfl x i c g y))))
  (fun u=>w e s 2 4 6 3 7 rfl h u q n g))
  (fun t=>w e s 2 4 7 3 6 rfl h t n q f))
  (fun r=>w e s 2 7 3 6 8 rfl g n q r c)))
  (fun p=>b e 4 8 (fun q=>b e 4 7 (fun r=>b e 6 8 (fun t=>b e 1 3 (fun u=>b e 3 6 (fun v=>w e s 1 3 6 8 4 rfl u v t q j)
  (fun v=>b e 4 6 (fun x=>b e 5 7 (fun y=>w e s 1 3 5 7 4 rfl u o y r j)
  (fun y=>b e 1 5 (fun A=>w e s 0 2 5 1 3 rfl z d A u a)
  (fun A=>b e 1 7 (fun B=>b e 1 8 (fun C=>w e s 1 7 4 6 8 rfl B r x t C)
  (fun C=>w e s 1 5 7 2 8 rfl A y g c C))
  (fun B=>w e s 1 5 8 2 7 rfl A i c g B))))
  (fun x=>w e s 2 4 6 3 7 rfl h x v n g)))
  (fun u=>b e 1 8 (fun v=>b e 1 6 (fun x=>b e 1 7 (fun y=>w e s 1 6 8 4 7 rfl x t q r y)
  (fun y=>b e 1 5 (fun A=>b e 3 8 (fun B=>w e s 0 3 8 1 5 rfl a B v A m)
  (fun B=>w e s 1 3 8 2 7 rfl u B c g y))
  (fun A=>w e s 1 5 8 2 7 rfl A i c g y)))
  (fun x=>w e s 1 3 7 2 6 rfl u n g f x))
  (fun v=>w e s 1 3 7 2 8 rfl u n g c v)))
  (fun t=>w e s 0 4 2 8 6 rfl l h c t p))
  (fun r=>w e s 0 4 7 2 6 rfl l r g f p))
  (fun q=>w e s 0 4 8 2 6 rfl l q c f p)))
  (fun o=>w e s 2 7 3 5 8 rfl g n o i c)))
  (fun m=>w e s 0 4 2 8 5 rfl l h c i m)))
  (fun j=>b e 1 5 (fun l=>b e 1 3 (fun m=>w e s 0 2 5 1 3 rfl z d l m a)
  (fun m=>b e 3 7 (fun n=>b e 3 6 (fun o=>b e 5 7 (fun p=>w e s 0 2 5 7 3 rfl z d p n a)
  (fun p=>b e 6 8 (fun q=>b e 4 8 (fun r=>b e 4 7 (fun t=>w e s 3 6 8 4 7 rfl o q r t n)
  (fun t=>w e s 2 4 7 5 8 rfl h t p i c))
  (fun r=>w e s 2 4 8 5 7 rfl h r i p g))
  (fun q=>w e s 2 6 8 5 7 rfl f q i p g)))
  (fun o=>w e s 1 3 6 2 4 rfl m o f h j))
  (fun n=>w e s 1 3 7 2 4 rfl m n g h j)))
  (fun l=>w e s 1 4 2 8 5 rfl j h c i l)))))))
  (fun d=>b e 2 4 (fun f=>b e 2 6 (fun g=>b e 2 7 (fun h=>b e 3 6 (fun i=>b e 0 7 (fun j=>w e s 0 3 6 2 7 rfl a i g h j)
  (fun j=>b e 0 4 (fun l=>w e s 0 3 6 2 4 rfl a i g f l)
  (fun l=>b e 4 6 (fun m=>w e s 0 2 4 6 3 rfl z f m i a)
  (fun m=>b e 0 5 (fun n=>b e 3 5 (fun o=>w e s 0 2 6 3 5 rfl z g i o n)
  (fun o=>b e 1 6 (fun p=>b e 1 5 (fun q=>w e s 0 2 6 1 5 rfl z g p q n)
  (fun q=>b e 1 3 (fun r=>w e s 0 2 6 1 3 rfl z g p r a)
  (fun r=>b e 3 8 (fun t=>b e 4 8 (fun u=>w e s 0 2 4 8 3 rfl z f u t a)
  (fun u=>b e 1 4 (fun v=>b e 4 7 (fun x=>w e s 1 4 7 2 6 rfl v x h g p)
  (fun x=>b e 6 8 (fun y=>w e s 0 2 6 8 3 rfl z g y t a)
  (fun y=>b e 0 6 (fun A=>w e s 0 2 4 1 6 rfl z f v p A)
  (fun A=>w e s 0 6 8 4 7 rfl A y u x j))))
  (fun v=>w e s 1 4 8 2 5 rfl v u c d q)))
  (fun t=>w e s 1 3 8 2 5 rfl r t c d q))))
  (fun p=>b e 1 7 (fun q=>b e 1 3 (fun r=>w e s 0 2 7 1 3 rfl z h q r a)
  (fun r=>b e 1 8 (fun t=>b e 6 8 (fun u=>w e s 1 7 2 6 8 rfl q h g u t)
  (fun u=>b e 1 5 (fun v=>w e s 0 2 7 1 5 rfl z h q v n)
  (fun v=>w e s 1 5 2 8 6 rfl v d c u p)))
  (fun t=>w e s 1 3 5 2 8 rfl r o d c t)))
  (fun q=>w e s 0 4 6 1 7 rfl l m p q j))))
  (fun n=>b e 4 8 (fun o=>b e 3 8 (fun p=>w e s 0 2 4 8 3 rfl z f o p a)
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 0 2 4 7 3 rfl z f r q a)
  (fun r=>b e 0 6 (fun t=>w e s 0 2 7 3 6 rfl z h q i t)
  (fun t=>b e 5 7 (fun u=>b e 3 5 (fun v=>w e s 0 2 7 5 3 rfl z h u v a)
  (fun v=>b e 1 3 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 3 rfl z g y x a)
  (fun y=>b e 1 4 (fun A=>w e s 0 2 4 1 3 rfl z f A x a)
  (fun A=>w e s 0 6 1 4 7 rfl t y A r j)))
  (fun x=>b e 1 5 (fun y=>b e 1 6 (fun A=>w e s 1 5 7 2 6 rfl y u h g A)
  (fun A=>w e s 0 5 3 1 6 rfl n v x A t))
  (fun y=>w e s 1 3 8 2 5 rfl x p c d y))))
  (fun u=>w e s 0 5 7 4 6 rfl n u r m t))))
  (fun q=>b e 5 7 (fun r=>b e 5 8 (fun t=>w e s 2 4 8 5 7 rfl f o t r h)
  (fun t=>w e s 0 5 8 3 7 rfl n t p q j))
  (fun r=>w e s 2 5 7 3 8 rfl d r q p c))))
  (fun o=>w e s 0 4 8 2 5 rfl l o c d n))))))
  (fun i=>b e 1 7 (fun j=>b e 1 3 (fun l=>w e s 0 2 7 1 3 rfl z h j l a)
  (fun l=>b e 1 6 (fun m=>b e 4 6 (fun n=>w e s 1 6 4 2 7 rfl m n f h j)
  (fun n=>b e 4 7 (fun o=>w e s 1 6 2 4 7 rfl m g f o j)
  (fun o=>b e 0 6 (fun p=>w e s 0 2 7 1 6 rfl z h j m p)
  (fun p=>b e 0 7 (fun q=>w e s 0 2 6 1 7 rfl z g m j q)
  (fun q=>b e 4 8 (fun r=>b e 1 8 (fun t=>w e s 1 6 2 4 8 rfl m g f r t)
  (fun t=>b e 3 5 (fun u=>b e 5 7 (fun v=>w e s 0 2 7 5 3 rfl z h v u a)
  (fun v=>b e 0 5 (fun x=>b e 3 7 (fun y=>w e s 0 2 7 3 5 rfl z h y u x)
  (fun y=>b e 3 8 (fun A=>w e s 0 2 4 8 3 rfl z f r A a)
  (fun A=>w e s 2 5 7 3 8 rfl d v y A c)))
  (fun x=>w e s 0 5 7 4 6 rfl x v o n p)))
  (fun u=>w e s 1 3 5 2 8 rfl l u d c t)))
  (fun r=>b e 5 7 (fun t=>b e 1 5 (fun u=>w e s 1 5 7 2 6 rfl u t h g m)
  (fun u=>b e 3 8 (fun v=>b e 6 8 (fun x=>w e s 0 2 6 8 3 rfl z g x v a)
  (fun x=>w e s 0 6 8 4 7 rfl p x r o q))
  (fun v=>w e s 1 3 8 2 5 rfl l v c d u)))
  (fun t=>w e s 2 5 7 4 8 rfl d t o r c)))))))
  (fun m=>b e 4 8 (fun n=>b e 1 8 (fun o=>w e s 1 7 2 4 8 rfl j h f n o)
  (fun o=>b e 3 5 (fun p=>b e 5 7 (fun q=>w e s 0 2 7 5 3 rfl z h q p a)
  (fun q=>b e 3 8 (fun r=>w e s 0 2 4 8 3 rfl z f n r a)
  (fun r=>b e 3 7 (fun t=>b e 1 5 (fun u=>b e 0 6 (fun v=>w e s 0 3 7 2 6 rfl a t h g v)
  (fun v=>b e 0 4 (fun x=>w e s 0 3 7 2 4 rfl a t h f x)
  (fun x=>b e 1 4 (fun y=>b e 4 7 (fun A=>w e s 0 2 4 7 3 rfl z f A t a)
  (fun A=>b e 4 6 (fun B=>w e s 1 4 6 2 7 rfl y B g h j)
  (fun B=>b e 0 5 (fun C=>w e s 0 2 4 1 5 rfl z f y u C)
  (fun C=>w e s 0 5 7 4 6 rfl C q A B v))))
  (fun y=>w e s 0 4 1 3 6 rfl x y l i v))))
  (fun u=>w e s 1 3 8 2 5 rfl l r c d u))
  (fun t=>w e s 2 5 7 3 8 rfl d q t r c))))
  (fun p=>w e s 1 3 5 2 8 rfl l p d c o)))
  (fun n=>b e 1 4 (fun o=>b e 4 6 (fun p=>w e s 1 4 6 2 7 rfl o p g h j)
  (fun p=>b e 3 8 (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 3 rfl z g r q a)
  (fun r=>b e 3 5 (fun t=>b e 5 7 (fun u=>w e s 0 2 7 5 3 rfl z h u t a)
  (fun u=>b e 4 7 (fun v=>b e 3 7 (fun x=>w e s 0 2 4 7 3 rfl z f v x a)
  (fun x=>b e 0 7 (fun y=>w e s 0 2 4 1 7 rfl z f o j y)
  (fun y=>b e 0 4 (fun A=>w e s 0 2 7 1 4 rfl z h j o A)
  (fun A=>w e s 0 4 6 3 7 rfl A p i x y))))
  (fun v=>w e s 2 5 7 4 8 rfl d u v n c)))
  (fun t=>w e s 2 5 3 6 8 rfl d t i r c)))
  (fun q=>w e s 1 3 8 4 6 rfl l q n p m)))
  (fun o=>b e 3 8 (fun p=>b e 6 8 (fun q=>w e s 0 2 6 8 3 rfl z g q p a)
  (fun q=>w e s 1 3 6 8 4 rfl l i q n o))
  (fun p=>w e s 1 4 8 3 6 rfl o n p i m))))))
  (fun j=>b e 5 7 (fun l=>b e 3 5 (fun m=>w e s 0 2 7 5 3 rfl z h l m a)
  (fun m=>b e 6 8 (fun n=>b e 5 8 (fun o=>w e s 2 6 8 5 7 rfl g n o l h)
  (fun o=>b e 3 8 (fun p=>w e s 0 2 6 8 3 rfl z g n p a)
  (fun p=>b e 4 8 (fun q=>b e 4 7 (fun r=>w e s 2 6 8 4 7 rfl g n q r h)
  (fun r=>b e 0 4 (fun t=>w e s 0 2 6 8 4 rfl z g n q t)
  (fun t=>b e 0 6 (fun u=>w e s 0 2 4 8 6 rfl z f q n u)
  (fun u=>b e 1 6 (fun v=>b e 1 8 (fun x=>w e s 1 6 2 4 8 rfl v g f q x)
  (fun x=>b e 1 3 (fun y=>w e s 0 2 6 1 3 rfl z g v y a)
  (fun y=>w e s 1 3 5 2 8 rfl y m d c x)))
  (fun v=>w e s 0 4 7 1 6 rfl t r j v u)))))
  (fun q=>b e 1 4 (fun r=>b e 1 5 (fun t=>w e s 1 4 2 7 5 rfl r f h l t)
  (fun t=>b e 4 7 (fun u=>b e 3 7 (fun v=>w e s 0 2 4 7 3 rfl z f u v a)
  (fun v=>w e s 1 5 8 3 7 rfl t o p v j))
  (fun u=>w e s 1 5 8 4 7 rfl t o q u j)))
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 1 5 7 2 6 rfl u l h g t)
  (fun u=>w e s 1 4 8 2 5 rfl r q c d u))
  (fun t=>w e s 1 4 8 3 6 rfl r q p i t))))))
  (fun n=>w e s 2 5 3 6 8 rfl d m i n c)))
  (fun l=>b e 1 8 (fun m=>b e 0 6 (fun n=>b e 3 7 (fun o=>w e s 0 3 7 2 6 rfl a o h g n)
  (fun o=>b e 3 8 (fun p=>b e 1 6 (fun q=>w e s 0 3 8 1 6 rfl a p m q n)
  (fun q=>b e 1 5 (fun r=>b e 0 5 (fun t=>w e s 0 3 8 1 5 rfl a p m r t)
  (fun t=>b e 6 8 (fun u=>w e s 0 2 6 8 3 rfl z g u p a)
  (fun u=>b e 4 8 (fun v=>w e s 0 2 4 8 3 rfl z f v p a)
  (fun v=>b e 4 7 (fun x=>b e 0 4 (fun y=>w e s 0 4 7 2 6 rfl y x h g n)
  (fun y=>w e s 0 4 8 2 5 rfl y v c d t))
  (fun x=>w e s 1 6 8 4 7 rfl q u v x j)))))
  (fun r=>w e s 1 5 7 3 6 rfl r l o i q)))
  (fun p=>w e s 2 5 7 3 8 rfl d l o p c)))
  (fun n=>b e 4 8 (fun o=>b e 1 6 (fun p=>w e s 1 6 2 4 8 rfl p g f o m)
  (fun p=>b e 3 5 (fun q=>b e 0 5 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 5 rfl z h t q r)
  (fun t=>b e 3 8 (fun u=>w e s 0 2 4 8 3 rfl z f o u a)
  (fun u=>w e s 2 5 7 3 8 rfl d l t u c)))
  (fun r=>w e s 0 5 7 1 6 rfl r l j p n))
  (fun q=>w e s 1 6 3 5 7 rfl p i q l j)))
  (fun o=>b e 4 7 (fun p=>b e 3 7 (fun q=>w e s 0 2 4 7 3 rfl z f p q a)
  (fun q=>b e 3 8 (fun r=>b e 0 5 (fun t=>b e 1 5 (fun u=>w e s 0 3 8 1 5 rfl a r m u t)
  (fun u=>b e 1 6 (fun v=>b e 1 4 (fun x=>w e s 1 4 7 2 6 rfl x p h g v)
  (fun x=>w e s 1 4 8 2 5 rfl x o c d u))
  (fun v=>w e s 1 5 7 3 6 rfl u l q i v)))
  (fun t=>w e s 0 5 7 3 6 rfl t l q i n))
  (fun r=>w e s 2 5 7 3 8 rfl d l q r c)))
  (fun p=>w e s 2 5 7 4 8 rfl d l p o c))))
  (fun m=>w e s 1 7 5 2 8 rfl j l d c m)))))
  (fun h=>b e 4 7 (fun i=>b e 3 7 (fun j=>w e s 0 2 4 7 3 rfl z f i j a)
  (fun j=>b e 1 3 (fun l=>b e 1 6 (fun m=>w e s 0 2 6 1 3 rfl z g m l a)
  (fun m=>b e 1 4 (fun n=>w e s 0 2 4 1 3 rfl z f n l a)
  (fun n=>b e 4 8 (fun o=>b e 3 8 (fun p=>w e s 0 2 4 8 3 rfl z f o p a)
  (fun p=>b e 5 8 (fun q=>b e 5 7 (fun r=>b e 0 5 (fun t=>w e s 0 2 4 7 5 rfl z f i r t)
  (fun t=>b e 6 8 (fun u=>b e 4 6 (fun v=>w e s 4 6 8 5 7 rfl v u q r i)
  (fun v=>b e 0 4 (fun x=>w e s 0 2 6 8 4 rfl z g u o x)
  (fun x=>b e 1 5 (fun y=>b e 1 7 (fun A=>w e s 1 5 8 4 7 rfl y q o i A)
  (fun A=>b e 3 6 (fun B=>w e s 1 3 6 8 5 rfl l B u q y)
  (fun B=>w e s 1 4 6 3 7 rfl n v B j A)))
  (fun y=>w e s 0 4 6 1 5 rfl x v m y t))))
  (fun u=>b e 1 7 (fun v=>b e 1 5 (fun x=>w e s 1 5 8 4 7 rfl x q o i v)
  (fun x=>w e s 1 5 2 8 6 rfl x d c u m))
  (fun v=>w e s 1 6 8 2 7 rfl m u c h v))))
  (fun r=>w e s 2 5 7 3 8 rfl d r j p c))
  (fun q=>w e s 2 5 8 3 7 rfl d q p j h)))
  (fun o=>b e 1 7 (fun p=>b e 1 5 (fun q=>b e 0 4 (fun r=>w e s 0 3 1 7 4 rfl a l p i r)
  (fun r=>b e 0 7 (fun t=>b e 0 6 (fun u=>w e s 0 6 2 4 7 rfl u g f i t)
  (fun u=>b e 0 5 (fun v=>b e 3 5 (fun x=>w e s 0 3 5 1 7 rfl a x q p t)
  (fun x=>b e 5 8 (fun y=>b e 1 8 (fun A=>w e s 0 3 1 8 5 rfl a l A y v)
  (fun A=>w e s 0 4 8 1 6 rfl r o A m u))
  (fun y=>w e s 2 7 3 5 8 rfl h j x y c)))
  (fun v=>w e s 0 4 8 2 5 rfl r o c d v)))
  (fun t=>w e s 0 4 8 2 7 rfl r o c h t)))
  (fun q=>w e s 1 4 8 2 5 rfl n o c d q))
  (fun p=>w e s 1 4 8 2 7 rfl n o c h p)))))
  (fun l=>b e 1 8 (fun m=>b e 1 5 (fun n=>b e 3 8 (fun o=>b e 0 5 (fun p=>w e s 0 3 8 1 5 rfl a o m n p)
  (fun p=>b e 6 8 (fun q=>w e s 0 2 6 8 3 rfl z g q o a)
  (fun q=>b e 3 6 (fun r=>b e 4 8 (fun t=>w e s 0 2 4 8 3 rfl z f t o a)
  (fun t=>b e 0 4 (fun u=>w e s 0 3 6 2 4 rfl a r g f u)
  (fun u=>w e s 0 4 8 2 5 rfl u t c d p)))
  (fun r=>w e s 2 7 3 6 8 rfl h j r q c))))
  (fun o=>b e 5 8 (fun p=>b e 5 7 (fun q=>b e 4 8 (fun r=>w e s 1 5 7 4 8 rfl n q i r m)
  (fun r=>b e 1 4 (fun t=>w e s 1 4 7 5 8 rfl t i q p m)
  (fun t=>b e 1 7 (fun u=>b e 1 6 (fun v=>w e s 1 6 2 4 7 rfl v g f i u)
  (fun v=>b e 3 6 (fun x=>b e 4 6 (fun y=>w e s 0 2 4 6 3 rfl z f y x a)
  (fun y=>w e s 1 3 8 4 6 rfl l o r y v))
  (fun x=>w e s 1 4 8 3 6 rfl t r o x v)))
  (fun u=>w e s 1 3 8 2 7 rfl l o c h u))))
  (fun q=>w e s 2 5 7 3 8 rfl d q j o c))
  (fun p=>w e s 2 5 8 3 7 rfl d p o j h)))
  (fun n=>w e s 1 3 7 2 5 rfl l j h d n))
  (fun m=>w e s 1 3 7 2 8 rfl l j h c m))))
  (fun i=>b e 4 8 (fun j=>b e 3 8 (fun l=>w e s 0 2 4 8 3 rfl z f j l a)
  (fun l=>b e 6 8 (fun m=>b e 0 4 (fun n=>w e s 0 2 6 8 4 rfl z g m j n)
  (fun n=>b e 0 5 (fun o=>b e 5 8 (fun p=>w e s 0 2 4 8 5 rfl z f j p o)
  (fun p=>b e 3 7 (fun q=>b e 0 6 (fun r=>w e s 0 2 4 8 6 rfl z f j m r)
  (fun r=>b e 1 7 (fun t=>b e 1 5 (fun u=>w e s 0 3 7 1 5 rfl a q t u o)
  (fun u=>b e 1 4 (fun v=>b e 1 3 (fun x=>w e s 0 2 4 1 3 rfl z f v x a)
  (fun x=>w e s 1 3 8 2 5 rfl x l c d u))
  (fun v=>w e s 1 4 7 2 5 rfl v i h d u)))
  (fun t=>b e 1 8 (fun u=>b e 1 6 (fun v=>w e s 1 6 2 4 8 rfl v g f j u)
  (fun v=>w e s 0 4 7 1 6 rfl n i t v r))
  (fun u=>w e s 1 7 2 5 8 rfl t h d p u))))
  (fun q=>w e s 2 5 8 3 7 rfl d p l q h)))
  (fun o=>w e s 0 4 7 2 5 rfl n i h d o)))
  (fun m=>b e 4 6 (fun n=>b e 3 6 (fun o=>w e s 0 2 4 6 3 rfl z f n o a)
  (fun o=>b e 3 7 (fun p=>b e 3 5 (fun q=>b e 1 5 (fun r=>b e 0 5 (fun t=>b e 1 7 (fun u=>w e s 0 3 7 1 5 rfl a p u r t)
  (fun u=>b e 1 6 (fun v=>w e s 0 2 6 1 5 rfl z g v r t)
  (fun v=>w e s 1 6 8 2 7 rfl v m c h u)))
  (fun t=>b e 0 6 (fun u=>b e 0 4 (fun v=>b e 5 8 (fun x=>w e s 0 3 5 8 4 rfl a q x j v)
  (fun x=>b e 0 7 (fun y=>b e 1 7 (fun A=>w e s 0 3 5 1 7 rfl a q r A y)
  (fun A=>b e 1 6 (fun B=>w e s 0 3 5 1 6 rfl a q r B u)
  (fun B=>w e s 1 6 8 2 7 rfl B m c h A)))
  (fun y=>w e s 0 5 8 2 7 rfl t x c h y)))
  (fun v=>w e s 0 4 7 2 5 rfl v i h d t))
  (fun u=>w e s 0 5 2 8 6 rfl t d c m u)))
  (fun r=>b e 1 4 (fun t=>b e 1 3 (fun u=>w e s 0 2 4 1 3 rfl z f t u a)
  (fun u=>w e s 1 3 8 2 5 rfl u l c d r))
  (fun t=>w e s 1 4 7 2 5 rfl t i h d r)))
  (fun q=>w e s 2 5 3 6 8 rfl d q o m c))
  (fun p=>w e s 2 7 3 6 8 rfl h p o m c)))
  (fun n=>w e s 2 7 4 6 8 rfl h i n m c))))
  (fun j=>b e 5 8 (fun l=>b e 5 7 (fun m=>b e 6 8 (fun n=>b e 0 5 (fun o=>w e s 0 2 6 8 5 rfl z g n l o)
  (fun o=>b e 0 4 (fun p=>b e 3 6 (fun q=>w e s 0 3 6 2 4 rfl a q g f p)
  (fun q=>b e 3 8 (fun r=>w e s 0 2 6 8 3 rfl z g n r a)
  (fun r=>b e 1 4 (fun t=>b e 1 8 (fun u=>w e s 1 4 2 6 8 rfl t f g n u)
  (fun u=>b e 1 3 (fun v=>w e s 0 2 4 1 3 rfl z f t v a)
  (fun v=>b e 4 6 (fun x=>b e 1 5 (fun y=>w e s 1 4 6 8 5 rfl t x n l y)
  (fun y=>w e s 1 3 8 2 5 rfl v r c d y))
  (fun x=>w e s 1 3 6 4 8 rfl v q x j u))))
  (fun t=>b e 1 6 (fun u=>b e 1 7 (fun v=>w e s 1 6 8 5 7 rfl u n l m v)
  (fun v=>w e s 1 4 8 2 7 rfl t j c h v))
  (fun u=>w e s 1 4 8 3 6 rfl t j r q u)))))
  (fun p=>w e s 0 4 7 2 5 rfl p i h d o)))
  (fun n=>b e 4 6 (fun o=>b e 3 6 (fun p=>w e s 0 2 4 6 3 rfl z f o p a)
  (fun p=>b e 3 7 (fun q=>b e 3 5 (fun r=>b e 1 4 (fun t=>b e 1 3 (fun u=>w e s 0 2 4 1 3 rfl z f t u a)
  (fun u=>b e 1 7 (fun v=>b e 0 4 (fun x=>w e s 0 3 7 1 4 rfl a q v t x)
  (fun x=>b e 0 7 (fun y=>w e s 0 2 4 1 7 rfl z f t v y)
  (fun y=>w e s 0 4 8 2 7 rfl x j c h y)))
  (fun v=>b e 1 6 (fun x=>b e 3 8 (fun y=>b e 0 7 (fun A=>w e s 0 3 8 5 7 rfl a y l m A)
  (fun A=>b e 0 6 (fun B=>w e s 0 2 4 1 6 rfl z f t x B)
  (fun B=>w e s 0 6 3 1 7 rfl B p u v A)))
  (fun y=>w e s 1 3 8 2 7 rfl u y c h v))
  (fun x=>w e s 1 6 8 2 7 rfl x n c h v))))
  (fun t=>b e 1 7 (fun u=>b e 1 8 (fun v=>w e s 1 7 3 5 8 rfl u q r l v)
  (fun v=>w e s 1 4 7 2 8 rfl t i h c v))
  (fun u=>w e s 1 4 8 2 7 rfl t j c h u)))
  (fun r=>w e s 2 5 3 6 8 rfl d r p n c))
  (fun q=>w e s 2 7 3 6 8 rfl h q p n c)))
  (fun o=>w e s 2 7 4 6 8 rfl h i o n c)))
  (fun m=>w e s 2 5 7 4 8 rfl d m i j c))
  (fun l=>w e s 2 5 8 4 7 rfl d l j i h)))))
  (fun g=>b e 2 7 (fun h=>b e 4 8 (fun i=>b e 3 8 (fun j=>w e s 0 2 4 8 3 rfl z f i j a)
  (fun j=>b e 1 3 (fun l=>b e 1 7 (fun m=>w e s 0 2 7 1 3 rfl z h m l a)
  (fun m=>b e 1 4 (fun n=>w e s 0 2 4 1 3 rfl z f n l a)
  (fun n=>b e 5 7 (fun o=>b e 5 8 (fun p=>w e s 2 4 8 5 7 rfl f i p o h)
  (fun p=>b e 3 6 (fun q=>b e 3 5 (fun r=>w e s 0 2 7 5 3 rfl z h o r a)
  (fun r=>b e 6 8 (fun t=>b e 0 4 (fun u=>w e s 0 3 6 8 4 rfl a q t i u)
  (fun u=>b e 0 6 (fun v=>w e s 0 2 4 8 6 rfl z f i t v)
  (fun v=>b e 0 5 (fun x=>b e 4 7 (fun y=>w e s 0 2 4 7 5 rfl z f y o x)
  (fun y=>b e 1 6 (fun A=>b e 1 5 (fun B=>w e s 0 3 6 1 5 rfl a q A B x)
  (fun B=>b e 4 6 (fun C=>w e s 0 2 4 6 3 rfl z f C q a)
  (fun C=>w e s 1 4 6 2 5 rfl n C g d B)))
  (fun A=>w e s 0 4 7 1 6 rfl u y m A v)))
  (fun x=>w e s 0 5 8 2 6 rfl x p c g v))))
  (fun t=>w e s 2 5 3 8 6 rfl d r j t g)))
  (fun q=>w e s 2 5 8 3 6 rfl d p j q g)))
  (fun o=>b e 3 7 (fun p=>b e 1 6 (fun q=>b e 4 7 (fun r=>w e s 0 2 4 7 3 rfl z f r p a)
  (fun r=>b e 4 6 (fun t=>b e 3 6 (fun u=>w e s 0 2 4 6 3 rfl z f t u a)
  (fun u=>b e 5 8 (fun v=>b e 0 4 (fun x=>w e s 0 3 1 6 4 rfl a l q t x)
  (fun x=>b e 0 5 (fun y=>w e s 0 2 4 8 5 rfl z f i v y)
  (fun y=>w e s 0 4 1 7 5 rfl x n m o y)))
  (fun v=>w e s 2 5 8 3 6 rfl d v j u g)))
  (fun t=>w e s 2 5 7 4 6 rfl d o r t g)))
  (fun q=>w e s 1 6 2 5 7 rfl q g d o m))
  (fun p=>w e s 2 5 7 3 8 rfl d o p j c)))))
  (fun l=>b e 1 6 (fun m=>b e 1 5 (fun n=>b e 0 6 (fun o=>b e 3 5 (fun p=>w e s 0 3 5 1 6 rfl a p n m o)
  (fun p=>b e 6 8 (fun q=>w e s 0 2 4 8 6 rfl z f i q o)
  (fun q=>w e s 2 5 3 8 6 rfl d p j q g)))
  (fun o=>b e 3 6 (fun p=>b e 0 5 (fun q=>w e s 0 3 6 1 5 rfl a p m n q)
  (fun q=>b e 5 8 (fun r=>b e 5 7 (fun t=>w e s 2 4 8 5 7 rfl f i r t h)
  (fun t=>b e 3 7 (fun u=>b e 4 6 (fun v=>w e s 0 2 4 6 3 rfl z f v p a)
  (fun v=>b e 4 7 (fun x=>w e s 0 2 4 7 3 rfl z f x u a)
  (fun x=>w e s 0 5 7 4 6 rfl q t x v o)))
  (fun u=>w e s 2 5 7 3 8 rfl d t u j c)))
  (fun r=>w e s 0 5 8 2 6 rfl q r c g o)))
  (fun p=>b e 5 8 (fun q=>b e 5 7 (fun r=>w e s 2 4 8 5 7 rfl f i q r h)
  (fun r=>b e 3 7 (fun t=>b e 4 6 (fun u=>w e s 1 5 8 4 6 rfl n q i u m)
  (fun u=>b e 4 7 (fun v=>w e s 0 2 4 7 3 rfl z f v t a)
  (fun v=>w e s 2 5 7 4 6 rfl d r v u g)))
  (fun t=>w e s 2 5 7 3 6 rfl d r t p g)))
  (fun q=>w e s 2 5 8 3 6 rfl d q j p g))))
  (fun n=>w e s 1 3 8 2 5 rfl l j c d n))
  (fun m=>w e s 1 3 8 2 6 rfl l j c g m))))
  (fun i=>b e 1 4 (fun j=>b e 1 3 (fun l=>w e s 0 2 4 1 3 rfl z f j l a)
  (fun l=>b e 3 6 (fun m=>b e 4 6 (fun n=>w e s 0 2 4 6 3 rfl z f n m a)
  (fun n=>b e 5 8 (fun o=>b e 1 6 (fun p=>b e 0 4 (fun q=>w e s 0 3 6 1 4 rfl a m p j q)
  (fun q=>b e 0 6 (fun r=>w e s 0 2 4 1 6 rfl z f j p r)
  (fun r=>w e s 0 4 8 2 6 rfl q i c g r)))
  (fun p=>b e 3 8 (fun q=>b e 3 5 (fun r=>b e 5 7 (fun t=>w e s 0 2 7 5 3 rfl z h t r a)
  (fun t=>b e 1 7 (fun u=>b e 0 4 (fun v=>w e s 0 2 7 1 4 rfl z h u j v)
  (fun v=>b e 0 6 (fun x=>b e 0 5 (fun y=>w e s 0 5 8 3 6 rfl y o q m x)
  (fun y=>w e s 0 4 6 2 5 rfl v n g d y))
  (fun x=>w e s 0 4 8 2 6 rfl v i c g x)))
  (fun u=>w e s 1 6 2 5 7 rfl p g d t u)))
  (fun r=>w e s 1 3 5 2 6 rfl l r d g p))
  (fun q=>w e s 1 3 8 2 6 rfl l q c g p)))
  (fun o=>w e s 2 5 8 4 6 rfl d o i n g)))
  (fun m=>b e 1 5 (fun n=>b e 5 7 (fun o=>w e s 1 4 2 7 5 rfl j f h o n)
  (fun o=>b e 4 7 (fun p=>b e 3 7 (fun q=>w e s 0 2 4 7 3 rfl z f p q a)
  (fun q=>w e s 2 5 7 3 6 rfl d o q m g))
  (fun p=>w e s 2 5 7 4 8 rfl d o p i c)))
  (fun n=>w e s 1 3 6 2 5 rfl l m g d n))))
  (fun j=>b e 1 6 (fun l=>b e 1 5 (fun m=>b e 0 5 (fun n=>b e 3 6 (fun o=>w e s 0 3 6 1 5 rfl a o l m n)
  (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 5 rfl z h p m n)
  (fun p=>b e 5 7 (fun q=>b e 0 4 (fun r=>w e s 0 4 2 7 5 rfl r f h q n)
  (fun r=>b e 0 6 (fun t=>b e 0 7 (fun u=>w e s 0 6 1 5 7 rfl t l m q u)
  (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>w e s 0 5 8 1 6 rfl n x v l t)
  (fun x=>b e 3 5 (fun y=>w e s 0 2 7 5 3 rfl z h q y a)
  (fun y=>w e s 2 6 3 5 8 rfl g o y x c)))
  (fun v=>w e s 0 4 8 1 7 rfl r i v p u)))
  (fun t=>w e s 0 4 8 2 6 rfl r i c g t)))
  (fun q=>b e 4 7 (fun r=>b e 3 7 (fun t=>w e s 0 2 4 7 3 rfl z f r t a)
  (fun t=>w e s 2 5 7 3 6 rfl d q t o g))
  (fun r=>w e s 2 5 7 4 8 rfl d q r i c)))))
  (fun n=>b e 0 4 (fun o=>b e 3 7 (fun p=>w e s 0 3 7 2 4 rfl a p h f o)
  (fun p=>b e 4 6 (fun q=>b e 1 7 (fun r=>w e s 1 6 4 2 7 rfl l q f h r)
  (fun r=>b e 3 8 (fun t=>b e 6 8 (fun u=>w e s 0 3 8 6 4 rfl a t u q o)
  (fun u=>b e 0 6 (fun v=>b e 1 8 (fun x=>w e s 0 3 8 1 6 rfl a t x l v)
  (fun x=>b e 3 6 (fun y=>w e s 0 2 4 6 3 rfl z f q y a)
  (fun y=>w e s 1 7 3 6 8 rfl r p y u x)))
  (fun v=>w e s 0 5 2 8 6 rfl n d c u v)))
  (fun t=>w e s 1 4 8 3 7 rfl j i t p r)))
  (fun q=>b e 5 8 (fun r=>b e 5 7 (fun t=>b e 3 5 (fun u=>w e s 0 2 7 5 3 rfl z h t u a)
  (fun u=>b e 1 7 (fun v=>b e 6 8 (fun x=>w e s 1 6 8 5 7 rfl l x r t v)
  (fun x=>b e 3 8 (fun y=>b e 3 6 (fun A=>w e s 1 5 8 3 6 rfl m r y A l)
  (fun A=>w e s 2 5 3 6 8 rfl d u A x c))
  (fun y=>w e s 2 5 3 8 6 rfl d u y x g)))
  (fun v=>b e 3 8 (fun x=>b e 3 6 (fun y=>w e s 1 5 8 3 6 rfl m r x y l)
  (fun y=>w e s 1 4 6 3 7 rfl j q y p v))
  (fun x=>w e s 1 4 8 3 7 rfl j i x p v))))
  (fun t=>b e 3 8 (fun u=>b e 3 6 (fun v=>w e s 1 5 8 3 6 rfl m r u v l)
  (fun v=>w e s 2 5 7 3 6 rfl d t p v g))
  (fun u=>w e s 2 5 7 3 8 rfl d t p u c)))
  (fun r=>w e s 2 5 8 4 6 rfl d r i q g))))
  (fun o=>w e s 0 4 8 2 5 rfl o i c d n)))
  (fun m=>w e s 1 4 8 2 5 rfl j i c d m))
  (fun l=>w e s 1 4 8 2 6 rfl j i c g l))))
  (fun h=>b e 1 3 (fun i=>b e 1 4 (fun j=>w e s 0 2 4 1 3 rfl z f j i a)
  (fun j=>b e 4 7 (fun l=>b e 3 7 (fun m=>w e s 0 2 4 7 3 rfl z f l m a)
  (fun m=>b e 1 7 (fun n=>b e 0 4 (fun o=>w e s 0 3 1 7 4 rfl a i n l o)
  (fun o=>b e 4 8 (fun p=>b e 3 8 (fun q=>w e s 0 2 4 8 3 rfl z f p q a)
  (fun q=>b e 6 8 (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>b e 4 6 (fun v=>w e s 4 6 8 5 7 rfl v r t u l)
  (fun v=>b e 1 5 (fun x=>w e s 1 5 8 4 7 rfl x t p l n)
  (fun x=>w e s 1 4 6 2 5 rfl j v g d x)))
  (fun u=>w e s 2 5 7 3 8 rfl d u m q c))
  (fun t=>w e s 2 5 8 3 7 rfl d t q m h))
  (fun r=>w e s 2 6 8 3 7 rfl g r q m h)))
  (fun p=>b e 1 6 (fun q=>b e 1 5 (fun r=>b e 0 7 (fun t=>b e 3 6 (fun u=>w e s 0 3 6 1 7 rfl a u q n t)
  (fun u=>b e 5 7 (fun v=>w e s 0 3 1 5 7 rfl a i r v t)
  (fun v=>w e s 2 5 7 3 6 rfl d v m u g)))
  (fun t=>w e s 0 4 8 2 7 rfl o p c h t))
  (fun r=>w e s 1 4 8 2 5 rfl j p c d r))
  (fun q=>w e s 1 4 8 2 6 rfl j p c g q))))
  (fun n=>b e 4 8 (fun o=>b e 4 6 (fun p=>b e 3 8 (fun q=>w e s 0 2 4 8 3 rfl z f o q a)
  (fun q=>b e 6 8 (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>w e s 4 6 8 5 7 rfl p r t u l)
  (fun u=>w e s 2 5 7 3 8 rfl d u m q c))
  (fun t=>w e s 2 5 8 3 7 rfl d t q m h))
  (fun r=>w e s 2 6 8 3 7 rfl g r q m h)))
  (fun p=>w e s 1 4 6 2 7 rfl j p g h n))
  (fun o=>w e s 1 4 8 2 7 rfl j o c h n))))
  (fun l=>b e 1 8 (fun m=>b e 1 6 (fun n=>b e 1 5 (fun o=>b e 0 5 (fun p=>b e 3 8 (fun q=>w e s 0 3 8 1 5 rfl a q m o p)
  (fun q=>b e 3 6 (fun r=>w e s 0 3 6 1 5 rfl a r n o p)
  (fun r=>b e 5 8 (fun t=>w e s 0 3 1 8 5 rfl a i m t p)
  (fun t=>w e s 2 5 8 3 6 rfl d t q r g))))
  (fun p=>b e 0 4 (fun q=>b e 4 8 (fun r=>w e s 0 3 1 8 4 rfl a i m r q)
  (fun r=>b e 6 8 (fun t=>b e 5 8 (fun u=>b e 5 7 (fun v=>b e 1 7 (fun x=>w e s 1 6 8 5 7 rfl n t u v x)
  (fun x=>w e s 1 4 8 2 7 rfl j r c h x))
  (fun v=>w e s 2 5 7 4 8 rfl d v l r c))
  (fun u=>w e s 2 5 8 4 7 rfl d u r l h))
  (fun t=>w e s 2 6 8 4 7 rfl g t r l h)))
  (fun q=>w e s 0 4 7 2 5 rfl q l h d p)))
  (fun o=>w e s 1 4 7 2 5 rfl j l h d o))
  (fun n=>w e s 1 4 7 2 6 rfl j l h g n))
  (fun m=>w e s 1 4 7 2 8 rfl j l h c m))))
  (fun i=>b e 1 5 (fun j=>b e 1 7 (fun l=>b e 3 7 (fun m=>b e 0 5 (fun n=>w e s 0 3 7 1 5 rfl a m l j n)
  (fun n=>b e 4 7 (fun o=>w e s 0 2 4 7 3 rfl z f o m a)
  (fun o=>b e 0 4 (fun p=>b e 1 4 (fun q=>w e s 0 3 7 1 4 rfl a m l q p)
  (fun q=>b e 1 6 (fun r=>b e 0 6 (fun t=>w e s 0 3 7 1 6 rfl a m l r t)
  (fun t=>b e 5 8 (fun u=>b e 5 7 (fun v=>b e 6 8 (fun x=>w e s 1 6 8 5 7 rfl r x u v l)
  (fun x=>w e s 0 5 2 8 6 rfl n d c x t))
  (fun v=>w e s 0 5 7 2 6 rfl n v h g t))
  (fun u=>w e s 0 5 8 2 6 rfl n u c g t)))
  (fun r=>w e s 1 4 7 2 6 rfl q o h g r)))
  (fun p=>w e s 0 4 7 2 5 rfl p o h d n))))
  (fun m=>b e 1 8 (fun n=>b e 1 6 (fun o=>b e 0 5 (fun p=>b e 3 8 (fun q=>w e s 0 3 8 1 5 rfl a q n j p)
  (fun q=>b e 6 8 (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>w e s 1 6 8 5 7 rfl o r t u l)
  (fun u=>w e s 2 5 7 3 8 rfl d u m q c))
  (fun t=>w e s 2 5 8 3 7 rfl d t q m h))
  (fun r=>w e s 2 6 8 3 7 rfl g r q m h)))
  (fun p=>b e 0 6 (fun q=>b e 3 8 (fun r=>w e s 0 3 8 1 6 rfl a r n o q)
  (fun r=>b e 6 8 (fun t=>b e 5 8 (fun u=>b e 5 7 (fun v=>w e s 1 6 8 5 7 rfl o t u v l)
  (fun v=>w e s 2 5 7 3 8 rfl d v m r c))
  (fun u=>w e s 2 5 8 3 7 rfl d u r m h))
  (fun t=>w e s 2 6 8 3 7 rfl g t r m h)))
  (fun q=>b e 5 8 (fun r=>b e 5 7 (fun t=>b e 6 8 (fun u=>w e s 1 6 8 5 7 rfl o u r t l)
  (fun u=>w e s 0 5 2 8 6 rfl p d c u q))
  (fun t=>w e s 0 5 7 2 6 rfl p t h g q))
  (fun r=>w e s 0 5 8 2 6 rfl p r c g q))))
  (fun o=>w e s 1 3 7 2 6 rfl i m h g o))
  (fun n=>w e s 1 3 7 2 8 rfl i m h c n)))
  (fun l=>b e 3 8 (fun m=>b e 3 6 (fun n=>b e 4 8 (fun o=>w e s 0 2 4 8 3 rfl z f o m a)
  (fun o=>b e 4 6 (fun p=>w e s 0 2 4 6 3 rfl z f p n a)
  (fun p=>b e 5 8 (fun q=>b e 1 6 (fun r=>w e s 1 5 8 3 6 rfl j q m n r)
  (fun r=>b e 6 8 (fun t=>b e 5 7 (fun u=>b e 3 7 (fun v=>w e s 3 6 8 5 7 rfl n t q u v)
  (fun v=>w e s 1 3 7 2 6 rfl i v h g r))
  (fun u=>w e s 1 6 2 5 7 rfl r g d u l))
  (fun t=>w e s 1 6 8 2 7 rfl r t c h l)))
  (fun q=>w e s 2 5 8 4 6 rfl d q o p g))))
  (fun n=>w e s 1 3 6 2 7 rfl i n g h l))
  (fun m=>w e s 1 3 8 2 7 rfl i m c h l)))
  (fun j=>b e 3 8 (fun l=>b e 3 7 (fun m=>b e 3 6 (fun n=>b e 4 8 (fun o=>w e s 0 2 4 8 3 rfl z f o l a)
  (fun o=>b e 4 7 (fun p=>w e s 0 2 4 7 3 rfl z f p m a)
  (fun p=>b e 6 8 (fun q=>b e 5 8 (fun r=>b e 5 7 (fun t=>w e s 3 6 8 5 7 rfl n q r t m)
  (fun t=>w e s 2 5 7 4 8 rfl d t p o c))
  (fun r=>w e s 2 5 8 4 7 rfl d r o p h))
  (fun q=>w e s 2 6 8 4 7 rfl g q o p h))))
  (fun n=>w e s 1 3 6 2 5 rfl i n g d j))
  (fun m=>w e s 1 3 7 2 5 rfl i m h d j))
  (fun l=>w e s 1 3 8 2 5 rfl i l c d j))))))
  (fun f=>b e 2 6 (fun g=>b e 2 7 (fun h=>b e 1 7 (fun i=>b e 1 3 (fun j=>w e s 0 2 7 1 3 rfl z h i j a)
  (fun j=>b e 1 4 (fun l=>b e 4 6 (fun m=>w e s 1 4 6 2 7 rfl l m g h i)
  (fun m=>b e 0 4 (fun n=>w e s 0 2 7 1 4 rfl z h i l n)
  (fun n=>b e 1 6 (fun o=>b e 4 7 (fun p=>w e s 1 4 7 2 6 rfl l p h g o)
  (fun p=>b e 0 6 (fun q=>w e s 0 2 7 1 6 rfl z h i o q)
  (fun q=>b e 0 5 (fun r=>b e 6 8 (fun t=>b e 1 8 (fun u=>w e s 1 7 2 6 8 rfl i h g t u)
  (fun u=>b e 3 5 (fun v=>b e 5 7 (fun x=>w e s 0 2 7 5 3 rfl z h x v a)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 6 8 5 rfl z g t y r)
  (fun y=>w e s 2 4 7 5 8 rfl f p x y c)))
  (fun v=>w e s 1 3 5 2 8 rfl j v d c u)))
  (fun t=>w e s 0 4 2 8 6 rfl n f c t q))
  (fun r=>w e s 0 5 2 4 6 rfl r d f m q))))
  (fun o=>b e 1 8 (fun p=>b e 6 8 (fun q=>w e s 1 7 2 6 8 rfl i h g q p)
  (fun q=>b e 5 8 (fun r=>b e 1 5 (fun t=>b e 0 6 (fun u=>b e 3 7 (fun v=>w e s 0 3 7 2 6 rfl a v h g u)
  (fun v=>b e 4 7 (fun x=>b e 4 8 (fun y=>w e s 1 5 8 4 7 rfl t r y x i)
  (fun y=>b e 0 5 (fun A=>w e s 0 2 7 1 5 rfl z h i t A)
  (fun A=>w e s 0 4 8 2 5 rfl n y c d A)))
  (fun x=>w e s 1 3 7 4 6 rfl j v x m o)))
  (fun u=>w e s 0 4 2 8 6 rfl n f c q u))
  (fun t=>w e s 1 5 2 4 6 rfl t d f m o))
  (fun r=>w e s 2 4 6 8 5 rfl f m q r d)))
  (fun p=>w e s 1 6 4 2 8 rfl o m f c p)))))
  (fun l=>b e 3 8 (fun m=>b e 3 5 (fun n=>b e 6 8 (fun o=>w e s 0 2 6 8 3 rfl z g o m a)
  (fun o=>b e 1 6 (fun p=>b e 0 6 (fun q=>w e s 0 2 7 1 6 rfl z h i p q)
  (fun q=>b e 0 5 (fun r=>b e 0 4 (fun t=>b e 4 8 (fun u=>w e s 0 4 8 3 5 rfl t u m n r)
  (fun u=>b e 1 5 (fun v=>w e s 0 2 6 1 5 rfl z g p v r)
  (fun v=>w e s 1 4 8 2 5 rfl l u c d v)))
  (fun t=>w e s 0 4 2 8 6 rfl t f c o q))
  (fun r=>w e s 0 5 2 8 6 rfl r d c o q)))
  (fun p=>w e s 1 4 2 8 6 rfl l f c o p)))
  (fun n=>w e s 1 3 5 2 4 rfl j n d f l))
  (fun m=>w e s 1 3 8 2 4 rfl j m c f l))))
  (fun i=>b e 4 7 (fun j=>b e 5 7 (fun l=>b e 3 5 (fun m=>w e s 0 2 7 5 3 rfl z h l m a)
  (fun m=>b e 6 8 (fun n=>b e 4 8 (fun o=>w e s 2 6 8 4 7 rfl g n o j h)
  (fun o=>b e 3 8 (fun p=>w e s 0 2 6 8 3 rfl z g n p a)
  (fun p=>w e s 2 4 8 3 5 rfl f o p m d)))
  (fun n=>b e 3 6 (fun o=>b e 0 7 (fun p=>w e s 0 3 6 2 7 rfl a o g h p)
  (fun p=>b e 0 6 (fun q=>b e 0 5 (fun r=>w e s 0 5 7 2 6 rfl r l h g q)
  (fun r=>b e 1 3 (fun t=>b e 0 4 (fun u=>w e s 0 4 7 2 6 rfl u j h g q)
  (fun u=>b e 4 6 (fun v=>w e s 0 2 7 4 6 rfl z h j v q)
  (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 3 rfl z g x t a)
  (fun x=>w e s 0 4 6 1 7 rfl u v x i p))))
  (fun t=>w e s 0 5 3 1 7 rfl r m t i p)))
  (fun q=>b e 1 8 (fun r=>b e 0 5 (fun t=>b e 0 4 (fun u=>b e 1 6 (fun v=>b e 1 4 (fun x=>w e s 0 2 6 1 4 rfl z g v x u)
  (fun x=>b e 1 3 (fun y=>w e s 0 2 6 1 3 rfl z g v y a)
  (fun y=>w e s 1 3 5 2 4 rfl y m d f x)))
  (fun v=>b e 1 5 (fun x=>b e 4 8 (fun y=>w e s 0 4 8 1 5 rfl u y r x t)
  (fun y=>b e 3 8 (fun A=>w e s 0 3 8 1 5 rfl a A r x t)
  (fun A=>w e s 2 4 8 3 5 rfl f y A m d)))
  (fun x=>w e s 1 5 2 8 6 rfl x d c n v)))
  (fun u=>w e s 0 4 2 8 6 rfl u f c n q))
  (fun t=>w e s 0 5 2 8 6 rfl t d c n q))
  (fun r=>w e s 0 6 8 1 7 rfl q n r i p))))
  (fun o=>w e s 2 5 3 6 8 rfl d m o n c))))
  (fun l=>b e 1 8 (fun m=>b e 1 4 (fun n=>b e 1 6 (fun o=>w e s 1 4 7 2 6 rfl n j h g o)
  (fun o=>b e 6 8 (fun p=>b e 4 8 (fun q=>w e s 2 6 8 4 7 rfl g p q j h)
  (fun q=>b e 3 8 (fun r=>w e s 0 2 6 8 3 rfl z g p r a)
  (fun r=>b e 3 7 (fun t=>b e 3 5 (fun u=>b e 1 5 (fun v=>w e s 1 4 7 3 5 rfl n j t u v)
  (fun v=>b e 4 6 (fun x=>b e 0 6 (fun y=>w e s 0 2 7 4 6 rfl z h j x y)
  (fun y=>b e 0 7 (fun A=>w e s 0 2 6 4 7 rfl z g x j A)
  (fun A=>w e s 0 6 1 5 7 rfl y o v l A)))
  (fun x=>w e s 1 5 2 4 6 rfl v d f x o)))
  (fun u=>w e s 2 4 8 3 5 rfl f q r u d))
  (fun t=>w e s 2 5 7 3 8 rfl d l t r c))))
  (fun p=>b e 5 8 (fun q=>b e 1 5 (fun r=>b e 0 5 (fun t=>b e 0 7 (fun u=>w e s 0 5 1 4 7 rfl t r n j u)
  (fun u=>b e 0 4 (fun v=>w e s 0 4 1 8 5 rfl v n m q t)
  (fun v=>w e s 0 4 2 5 7 rfl v f d l u)))
  (fun t=>b e 0 6 (fun u=>b e 0 4 (fun v=>w e s 0 4 7 2 6 rfl v j h g u)
  (fun v=>b e 4 8 (fun x=>b e 0 7 (fun y=>b e 3 8 (fun A=>w e s 0 3 8 4 7 rfl a A x j y)
  (fun A=>b e 3 7 (fun B=>w e s 0 3 7 2 6 rfl a B h g u)
  (fun B=>w e s 1 6 8 3 7 rfl o p A B i)))
  (fun y=>w e s 0 4 2 5 7 rfl v f d l y))
  (fun x=>w e s 0 4 8 2 5 rfl v x c d t)))
  (fun u=>w e s 0 5 2 8 6 rfl t d c p u)))
  (fun r=>w e s 1 5 2 8 6 rfl r d c p o))
  (fun q=>w e s 1 6 8 5 7 rfl o p q l i))))
  (fun n=>w e s 1 4 2 5 7 rfl n f d l i))
  (fun m=>w e s 1 7 5 2 8 rfl i l d c m)))
  (fun j=>b e 1 8 (fun l=>b e 1 5 (fun m=>b e 0 5 (fun n=>b e 3 8 (fun o=>w e s 0 3 8 1 5 rfl a o l m n)
  (fun o=>b e 3 7 (fun p=>b e 0 6 (fun q=>w e s 0 3 7 2 6 rfl a p h g q)
  (fun q=>b e 3 5 (fun r=>w e s 0 2 7 3 5 rfl z h p r n)
  (fun r=>b e 4 8 (fun t=>b e 0 4 (fun u=>w e s 0 4 8 1 5 rfl u t l m n)
  (fun u=>b e 1 6 (fun v=>w e s 0 2 6 1 5 rfl z g v m n)
  (fun v=>w e s 0 4 7 1 6 rfl u j i v q)))
  (fun t=>w e s 2 4 8 3 5 rfl f t o r d))))
  (fun p=>w e s 2 4 7 3 8 rfl f j p o c)))
  (fun n=>b e 0 7 (fun o=>b e 3 6 (fun p=>w e s 0 3 6 2 7 rfl a p g h o)
  (fun p=>b e 5 7 (fun q=>b e 1 6 (fun r=>w e s 1 5 7 2 6 rfl m q h g r)
  (fun r=>b e 1 3 (fun t=>w e s 0 3 1 5 7 rfl a t m q o)
  (fun t=>b e 4 6 (fun u=>b e 0 4 (fun v=>w e s 0 4 6 2 7 rfl v u g h o)
  (fun v=>b e 0 6 (fun x=>b e 5 8 (fun y=>b e 6 8 (fun A=>w e s 0 6 8 5 7 rfl x A y q o)
  (fun A=>b e 3 5 (fun B=>w e s 0 2 7 5 3 rfl z h q B a)
  (fun B=>w e s 2 5 3 6 8 rfl d B p A c)))
  (fun y=>w e s 0 4 2 8 5 rfl v f c y n))
  (fun x=>w e s 0 4 7 1 6 rfl v j i r x)))
  (fun u=>w e s 1 3 6 4 7 rfl t p u j i))))
  (fun q=>b e 4 8 (fun r=>b e 5 8 (fun t=>b e 1 4 (fun u=>b e 0 6 (fun v=>b e 3 7 (fun x=>w e s 0 3 7 2 6 rfl a x h g v)
  (fun x=>b e 3 8 (fun y=>b e 3 5 (fun A=>w e s 1 4 8 3 5 rfl u r y A m)
  (fun A=>w e s 2 4 7 3 5 rfl f j x A d))
  (fun y=>w e s 2 4 7 3 8 rfl f j x y c)))
  (fun v=>b e 4 6 (fun x=>b e 1 6 (fun y=>w e s 1 5 8 4 6 rfl m t r x y)
  (fun y=>w e s 0 5 7 1 6 rfl n q i y v))
  (fun x=>w e s 0 5 2 4 6 rfl n d f x v)))
  (fun u=>w e s 1 4 2 5 7 rfl u f d q i))
  (fun t=>w e s 2 4 7 5 8 rfl f j q t c))
  (fun r=>w e s 2 5 7 4 8 rfl d q j r c))))
  (fun o=>w e s 0 5 2 4 7 rfl n d f j o)))
  (fun m=>w e s 1 5 2 4 7 rfl m d f j i))
  (fun l=>w e s 1 7 4 2 8 rfl i j f c l))))
  (fun h=>b e 1 7 (fun i=>b e 3 7 (fun j=>b e 0 7 (fun l=>b e 3 6 (fun m=>w e s 0 2 6 3 7 rfl z g m j l)
  (fun m=>b e 1 6 (fun n=>w e s 0 2 6 1 7 rfl z g n i l)
  (fun n=>b e 1 5 (fun o=>b e 0 5 (fun p=>w e s 0 3 7 1 5 rfl a j i o p)
  (fun p=>b e 3 5 (fun q=>w e s 0 3 5 1 7 rfl a q o i l)
  (fun q=>b e 6 8 (fun r=>b e 4 6 (fun t=>b e 3 8 (fun u=>w e s 0 2 6 8 3 rfl z g r u a)
  (fun u=>b e 5 7 (fun v=>b e 1 3 (fun x=>w e s 0 3 1 5 7 rfl a x o v l)
  (fun x=>b e 1 4 (fun y=>b e 0 6 (fun A=>w e s 0 6 4 1 7 rfl A t y i l)
  (fun A=>w e s 0 5 3 1 6 rfl p q x n A))
  (fun y=>w e s 1 3 5 2 4 rfl x q d f y)))
  (fun v=>w e s 2 7 5 3 8 rfl h v q u c)))
  (fun t=>w e s 2 4 6 3 5 rfl f t m q d))
  (fun r=>w e s 2 5 3 6 8 rfl d q m r c))))
  (fun o=>b e 6 8 (fun p=>b e 4 6 (fun q=>b e 3 8 (fun r=>w e s 0 2 6 8 3 rfl z g p r a)
  (fun r=>b e 5 8 (fun t=>b e 0 5 (fun u=>w e s 0 2 6 8 5 rfl z g p t u)
  (fun u=>b e 4 7 (fun v=>w e s 0 2 6 4 7 rfl z g q v l)
  (fun v=>b e 1 4 (fun x=>b e 0 4 (fun y=>w e s 0 3 7 1 4 rfl a j i x y)
  (fun y=>w e s 0 4 7 2 5 rfl y v h d u))
  (fun x=>w e s 1 4 7 2 5 rfl x v h d o))))
  (fun t=>w e s 1 5 8 3 6 rfl o t r m n)))
  (fun q=>w e s 1 5 2 4 6 rfl o d f q n))
  (fun p=>w e s 1 5 2 8 6 rfl o d c p n)))))
  (fun l=>b e 0 5 (fun m=>b e 1 5 (fun n=>w e s 0 3 7 1 5 rfl a j i n m)
  (fun n=>b e 1 4 (fun o=>b e 0 4 (fun p=>w e s 0 3 7 1 4 rfl a j i o p)
  (fun p=>b e 4 8 (fun q=>b e 3 8 (fun r=>w e s 1 4 8 3 7 rfl o q r j i)
  (fun r=>b e 1 3 (fun t=>b e 5 7 (fun u=>w e s 0 3 1 7 5 rfl a t i u m)
  (fun u=>w e s 0 4 2 5 7 rfl p f d u l))
  (fun t=>w e s 1 3 8 2 5 rfl t r c d n)))
  (fun q=>w e s 0 4 8 2 7 rfl p q c h l)))
  (fun o=>b e 4 8 (fun p=>b e 4 7 (fun q=>b e 5 8 (fun r=>b e 3 5 (fun t=>w e s 3 5 8 4 7 rfl t r p q j)
  (fun t=>b e 5 7 (fun u=>b e 1 3 (fun v=>w e s 0 3 1 7 5 rfl a v i u m)
  (fun v=>w e s 1 3 5 2 4 rfl v t d f o))
  (fun u=>w e s 1 4 2 7 5 rfl o f h u n)))
  (fun r=>w e s 1 4 2 8 5 rfl o f c r n))
  (fun q=>w e s 1 4 7 2 5 rfl o q h d n))
  (fun p=>w e s 1 4 8 2 5 rfl o p c d n))))
  (fun m=>b e 5 8 (fun n=>b e 4 7 (fun o=>b e 0 4 (fun p=>b e 1 4 (fun q=>w e s 0 3 7 1 4 rfl a j i q p)
  (fun q=>b e 1 3 (fun r=>w e s 0 3 1 7 4 rfl a r i o p)
  (fun r=>b e 3 8 (fun t=>b e 1 5 (fun u=>w e s 1 5 8 3 7 rfl u n t j i)
  (fun u=>b e 4 8 (fun v=>b e 3 5 (fun x=>w e s 0 3 5 8 4 rfl a x n v p)
  (fun x=>w e s 1 3 5 2 4 rfl r x d f q))
  (fun v=>w e s 1 4 8 2 5 rfl q v c d u)))
  (fun t=>w e s 1 3 8 2 4 rfl r t c f q))))
  (fun p=>b e 4 8 (fun q=>b e 3 5 (fun r=>w e s 3 5 8 4 7 rfl r n q o j)
  (fun r=>b e 1 5 (fun t=>w e s 1 5 8 4 7 rfl t n q o i)
  (fun t=>b e 5 7 (fun u=>b e 1 4 (fun v=>w e s 1 4 8 5 7 rfl v q n u i)
  (fun v=>b e 1 3 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 3 rfl z g y x a)
  (fun y=>b e 4 6 (fun A=>b e 6 8 (fun B=>w e s 4 6 8 5 7 rfl A B n u o)
  (fun B=>w e s 1 4 2 8 6 rfl v f c B y))
  (fun A=>w e s 0 4 6 1 5 rfl p A y t m)))
  (fun x=>w e s 0 4 1 3 5 rfl p v x r m)))
  (fun u=>w e s 0 4 2 5 7 rfl p f d u l))))
  (fun q=>w e s 0 4 8 2 5 rfl p q c d m)))
  (fun o=>w e s 0 5 2 4 7 rfl m d f o l))
  (fun n=>w e s 0 5 8 2 7 rfl m n c h l))))
  (fun j=>b e 4 7 (fun l=>b e 1 3 (fun m=>b e 0 4 (fun n=>w e s 0 3 1 7 4 rfl a m i l n)
  (fun n=>b e 1 6 (fun o=>w e s 0 2 6 1 3 rfl z g o m a)
  (fun o=>b e 0 7 (fun p=>b e 1 4 (fun q=>w e s 0 3 1 4 7 rfl a m q l p)
  (fun q=>b e 6 8 (fun r=>b e 3 8 (fun t=>w e s 0 2 6 8 3 rfl z g r t a)
  (fun t=>b e 5 7 (fun u=>b e 4 6 (fun v=>w e s 0 2 6 4 7 rfl z g v l p)
  (fun v=>b e 1 5 (fun x=>w e s 0 3 1 5 7 rfl a m x u p)
  (fun x=>w e s 1 5 2 4 6 rfl x d f v o)))
  (fun u=>w e s 2 5 7 3 8 rfl d u j t c)))
  (fun r=>w e s 1 4 2 8 6 rfl q f c r o)))
  (fun p=>b e 4 8 (fun q=>b e 3 8 (fun r=>w e s 1 3 8 4 7 rfl m r q l i)
  (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>b e 1 5 (fun v=>w e s 1 5 8 4 7 rfl v t q l i)
  (fun v=>b e 6 8 (fun x=>b e 4 6 (fun y=>w e s 4 6 8 5 7 rfl y x t u l)
  (fun y=>w e s 1 5 2 4 6 rfl v d f y o))
  (fun x=>w e s 1 5 2 8 6 rfl v d c x o)))
  (fun u=>w e s 0 4 2 5 7 rfl n f d u p))
  (fun t=>w e s 2 5 8 3 7 rfl d t r j h)))
  (fun q=>w e s 0 4 8 2 7 rfl n q c h p)))))
  (fun m=>b e 1 8 (fun n=>b e 1 5 (fun o=>b e 1 4 (fun p=>b e 0 7 (fun q=>b e 3 8 (fun r=>w e s 0 3 8 1 7 rfl a r n i q)
  (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>w e s 1 4 7 5 8 rfl p l u t n)
  (fun u=>w e s 2 5 7 3 8 rfl d u j r c))
  (fun t=>w e s 2 5 8 3 7 rfl d t r j h)))
  (fun q=>b e 0 4 (fun r=>b e 0 5 (fun t=>w e s 0 4 7 1 5 rfl r l i o t)
  (fun t=>b e 5 8 (fun u=>b e 4 8 (fun v=>w e s 1 5 8 4 7 rfl o u v l i)
  (fun v=>b e 3 8 (fun x=>w e s 0 3 8 1 4 rfl a x n p r)
  (fun x=>w e s 2 4 8 3 7 rfl f v x j h)))
  (fun u=>w e s 0 5 8 2 7 rfl t u c h q)))
  (fun r=>b e 4 8 (fun t=>b e 5 8 (fun u=>w e s 1 5 8 4 7 rfl o u t l i)
  (fun u=>b e 3 5 (fun v=>b e 3 8 (fun x=>w e s 1 4 8 3 5 rfl p t x v o)
  (fun x=>w e s 2 5 8 3 7 rfl d u x j h))
  (fun v=>w e s 2 7 3 5 8 rfl h j v u c)))
  (fun t=>w e s 0 4 8 2 7 rfl r t c h q))))
  (fun p=>w e s 1 3 7 2 4 rfl m j h f p))
  (fun o=>w e s 1 3 7 2 5 rfl m j h d o))
  (fun n=>w e s 1 3 7 2 8 rfl m j h c n)))
  (fun l=>b e 3 8 (fun m=>b e 3 5 (fun n=>b e 6 8 (fun o=>w e s 0 2 6 8 3 rfl z g o m a)
  (fun o=>b e 4 6 (fun p=>b e 3 6 (fun q=>b e 0 5 (fun r=>w e s 0 2 6 3 5 rfl z g q n r)
  (fun r=>b e 0 6 (fun t=>b e 0 7 (fun u=>b e 1 4 (fun v=>w e s 0 6 4 1 7 rfl t p v i u)
  (fun v=>b e 1 8 (fun x=>w e s 0 3 8 1 7 rfl a m x i u)
  (fun x=>w e s 1 4 7 2 8 rfl v l h c x)))
  (fun u=>w e s 0 5 2 4 7 rfl r d f l u))
  (fun t=>w e s 0 5 2 8 6 rfl r d c o t)))
  (fun q=>w e s 2 7 3 6 8 rfl h j q o c))
  (fun p=>w e s 2 7 4 6 8 rfl h l p o c)))
  (fun n=>w e s 2 4 7 3 5 rfl f l j n d))
  (fun m=>w e s 2 4 7 3 8 rfl f l j m c))))
  (fun i=>b e 4 7 (fun j=>b e 1 4 (fun l=>b e 4 6 (fun m=>b e 0 7 (fun n=>w e s 0 2 6 4 7 rfl z g m j n)
  (fun n=>b e 6 8 (fun o=>b e 3 8 (fun p=>w e s 0 2 6 8 3 rfl z g o p a)
  (fun p=>b e 1 3 (fun q=>b e 0 6 (fun r=>w e s 0 3 1 4 6 rfl a q l m r)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 3 rfl z g t q a)
  (fun t=>b e 5 8 (fun u=>b e 5 7 (fun v=>w e s 4 6 8 5 7 rfl m o u v j)
  (fun v=>b e 1 5 (fun x=>w e s 1 4 6 8 5 rfl l m o u x)
  (fun x=>w e s 0 6 1 5 7 rfl r t x v n)))
  (fun u=>b e 3 7 (fun v=>b e 1 8 (fun x=>b e 1 5 (fun y=>b e 3 5 (fun A=>w e s 1 4 7 3 5 rfl l j v A y)
  (fun A=>b e 4 8 (fun B=>w e s 1 3 7 4 8 rfl q v j B x)
  (fun B=>w e s 2 4 8 3 5 rfl f B p A d)))
  (fun y=>w e s 1 5 8 2 7 rfl y u c h i))
  (fun x=>w e s 1 7 2 5 8 rfl i h d u x))
  (fun v=>w e s 2 5 8 3 7 rfl d u p v h)))))
  (fun q=>w e s 1 3 8 2 7 rfl q p c h i)))
  (fun o=>b e 1 6 (fun p=>b e 0 6 (fun q=>b e 3 7 (fun r=>w e s 0 3 7 4 6 rfl a r j m q)
  (fun r=>b e 3 6 (fun t=>b e 0 4 (fun u=>w e s 0 2 6 1 4 rfl z g p l u)
  (fun u=>b e 4 8 (fun v=>b e 3 8 (fun x=>w e s 0 3 8 4 6 rfl a x v m q)
  (fun x=>b e 5 8 (fun y=>b e 3 5 (fun A=>w e s 3 5 8 4 6 rfl A y v m t)
  (fun A=>b e 1 3 (fun B=>w e s 0 2 6 1 3 rfl z g p B a)
  (fun B=>w e s 1 3 5 2 7 rfl B A d h i)))
  (fun y=>w e s 2 5 8 3 7 rfl d y x r h)))
  (fun v=>w e s 0 4 8 2 7 rfl u v c h n)))
  (fun t=>w e s 2 7 3 6 8 rfl h r t o c)))
  (fun q=>w e s 0 6 8 2 7 rfl q o c h n))
  (fun p=>w e s 1 6 8 2 7 rfl p o c h i))))
  (fun m=>b e 1 6 (fun n=>b e 0 4 (fun o=>w e s 0 2 6 1 4 rfl z g n l o)
  (fun o=>b e 1 3 (fun p=>w e s 0 2 6 1 3 rfl z g n p a)
  (fun p=>b e 3 8 (fun q=>b e 3 5 (fun r=>b e 6 8 (fun t=>w e s 0 2 6 8 3 rfl z g t q a)
  (fun t=>b e 0 6 (fun u=>b e 0 7 (fun v=>w e s 0 6 1 4 7 rfl u n l j v)
  (fun v=>b e 4 8 (fun x=>b e 5 7 (fun y=>w e s 3 5 7 4 8 rfl r y j x q)
  (fun y=>w e s 0 4 2 5 7 rfl o f d y v))
  (fun x=>w e s 0 4 8 2 7 rfl o x c h v)))
  (fun u=>w e s 0 4 2 8 6 rfl o f c t u)))
  (fun r=>w e s 1 3 5 2 7 rfl p r d h i))
  (fun q=>w e s 1 3 8 2 7 rfl p q c h i))))
  (fun n=>w e s 1 6 4 2 7 rfl n m f h i)))
  (fun l=>b e 4 8 (fun m=>b e 5 7 (fun n=>b e 4 6 (fun o=>b e 1 3 (fun p=>b e 1 6 (fun q=>w e s 0 2 6 1 3 rfl z g q p a)
  (fun q=>b e 6 8 (fun r=>b e 5 8 (fun t=>w e s 4 6 8 5 7 rfl o r t n j)
  (fun t=>b e 1 8 (fun u=>b e 1 5 (fun v=>w e s 1 5 7 4 8 rfl v n j m u)
  (fun v=>w e s 1 4 2 8 5 rfl l f c t v))
  (fun u=>w e s 1 4 2 5 8 rfl l f d t u)))
  (fun r=>w e s 1 4 2 8 6 rfl l f c r q)))
  (fun p=>b e 3 8 (fun q=>b e 3 5 (fun r=>w e s 3 5 7 4 8 rfl r n j m q)
  (fun r=>w e s 1 3 5 2 4 rfl p r d f l))
  (fun q=>w e s 1 3 8 2 4 rfl p q c f l)))
  (fun o=>b e 1 6 (fun p=>b e 1 3 (fun q=>w e s 0 2 6 1 3 rfl z g p q a)
  (fun q=>b e 3 8 (fun r=>b e 3 5 (fun t=>w e s 3 5 7 4 8 rfl t n j m r)
  (fun t=>w e s 1 3 5 2 4 rfl q t d f l))
  (fun r=>w e s 1 3 8 2 4 rfl q r c f l)))
  (fun p=>w e s 1 6 4 2 7 rfl p o f h i)))
  (fun n=>w e s 1 4 2 5 7 rfl l f d n i))
  (fun m=>w e s 1 4 8 2 7 rfl l m c h i)))
  (fun j=>b e 1 8 (fun l=>b e 1 5 (fun m=>b e 0 5 (fun n=>b e 3 8 (fun o=>w e s 0 3 8 1 5 rfl a o l m n)
  (fun o=>b e 1 3 (fun p=>b e 5 8 (fun q=>w e s 0 3 1 8 5 rfl a p l q n)
  (fun q=>b e 4 8 (fun r=>b e 0 4 (fun t=>w e s 0 3 1 8 4 rfl a p l r t)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 3 rfl z g u p a)
  (fun u=>b e 6 8 (fun v=>b e 0 6 (fun x=>w e s 0 3 1 8 6 rfl a p l v x)
  (fun x=>w e s 0 4 7 1 6 rfl t j i u x))
  (fun v=>w e s 1 6 8 2 7 rfl u v c h i))))
  (fun r=>w e s 2 5 8 4 7 rfl d q r j h)))
  (fun p=>w e s 1 3 8 2 7 rfl p o c h i)))
  (fun n=>b e 0 7 (fun o=>b e 0 4 (fun p=>b e 3 8 (fun q=>b e 1 4 (fun r=>w e s 0 3 8 1 4 rfl a q l r p)
  (fun r=>b e 4 8 (fun t=>b e 5 7 (fun u=>b e 3 7 (fun v=>w e s 0 4 8 3 7 rfl p t q v o)
  (fun v=>b e 1 3 (fun x=>w e s 0 3 1 5 7 rfl a x m u o)
  (fun x=>w e s 1 3 7 2 4 rfl x v h f r)))
  (fun u=>w e s 1 4 2 5 7 rfl r f d u i))
  (fun t=>w e s 1 4 8 2 7 rfl r t c h i)))
  (fun q=>b e 3 7 (fun r=>b e 1 3 (fun t=>b e 1 4 (fun u=>w e s 0 4 1 3 7 rfl p u t r o)
  (fun u=>b e 4 8 (fun v=>w e s 0 3 1 8 4 rfl a t l v p)
  (fun v=>w e s 1 4 8 2 7 rfl u v c h i)))
  (fun t=>w e s 1 3 8 2 7 rfl t q c h i))
  (fun r=>w e s 2 4 7 3 8 rfl f j r q c)))
  (fun p=>w e s 0 4 7 2 5 rfl p j h d n))
  (fun o=>w e s 0 5 2 4 7 rfl n d f j o)))
  (fun m=>w e s 1 5 2 4 7 rfl m d f j i))
  (fun l=>w e s 1 7 4 2 8 rfl i j f c l)))))
  (fun g=>b e 2 7 (fun h=>b e 1 4 (fun i=>b e 4 7 (fun j=>b e 0 4 (fun l=>b e 1 7 (fun m=>w e s 0 2 7 1 4 rfl z h m i l)
  (fun m=>b e 3 5 (fun n=>b e 5 7 (fun o=>w e s 0 2 7 5 3 rfl z h o n a)
  (fun o=>b e 1 8 (fun p=>b e 1 6 (fun q=>b e 3 8 (fun r=>w e s 0 3 8 1 4 rfl a r p i l)
  (fun r=>b e 3 6 (fun t=>w e s 0 3 6 1 4 rfl a t q i l)
  (fun t=>b e 5 8 (fun u=>b e 4 8 (fun v=>w e s 0 3 5 8 4 rfl a n u v l)
  (fun v=>w e s 2 4 8 3 6 rfl f v r t g))
  (fun u=>w e s 2 5 8 3 6 rfl d u r t g))))
  (fun q=>w e s 1 6 2 5 7 rfl q g d o m))
  (fun p=>w e s 1 7 5 2 8 rfl m o d c p)))
  (fun n=>b e 3 6 (fun o=>b e 1 6 (fun p=>w e s 0 3 6 1 4 rfl a o p i l)
  (fun p=>b e 5 7 (fun q=>b e 1 3 (fun r=>b e 0 6 (fun t=>w e s 0 4 1 3 6 rfl l i r o t)
  (fun t=>b e 0 7 (fun u=>w e s 0 3 1 4 7 rfl a r i j u)
  (fun u=>b e 1 8 (fun v=>b e 4 8 (fun x=>w e s 0 3 1 8 4 rfl a r v x l)
  (fun x=>b e 3 8 (fun y=>w e s 0 3 8 1 4 rfl a y v i l)
  (fun y=>w e s 2 4 8 3 5 rfl f x y n d)))
  (fun v=>b e 4 6 (fun x=>b e 5 8 (fun y=>b e 6 8 (fun A=>w e s 4 6 8 5 7 rfl x A y q j)
  (fun A=>w e s 0 6 8 1 7 rfl t A v m u))
  (fun y=>w e s 1 6 2 5 8 rfl p g d y v))
  (fun x=>w e s 1 6 4 2 8 rfl p x f c v)))))
  (fun r=>w e s 1 3 5 2 6 rfl r n d g p))
  (fun q=>w e s 1 6 2 5 7 rfl p g d q m)))
  (fun o=>b e 5 8 (fun p=>b e 6 8 (fun q=>b e 4 6 (fun r=>b e 5 7 (fun t=>w e s 4 6 8 5 7 rfl r q p t j)
  (fun t=>b e 1 6 (fun u=>b e 1 5 (fun v=>w e s 1 4 6 8 5 rfl i r q p v)
  (fun v=>b e 1 3 (fun x=>w e s 0 3 1 6 4 rfl a x u r l)
  (fun x=>w e s 1 3 6 2 5 rfl x o g d v)))
  (fun u=>w e s 1 6 2 5 7 rfl u g d t m)))
  (fun r=>w e s 2 4 6 3 5 rfl f r o n d))
  (fun q=>w e s 2 5 3 6 8 rfl d n o q c))
  (fun p=>w e s 2 6 3 5 8 rfl g o n p c)))))
  (fun l=>b e 4 6 (fun m=>b e 0 6 (fun n=>w e s 0 2 7 4 6 rfl z h j m n)
  (fun n=>b e 4 8 (fun o=>b e 6 8 (fun p=>b e 1 3 (fun q=>b e 3 8 (fun r=>w e s 1 3 8 6 4 rfl q r p m i)
  (fun r=>b e 3 6 (fun t=>w e s 1 3 6 8 4 rfl q t p o i)
  (fun t=>b e 5 8 (fun u=>b e 5 7 (fun v=>w e s 4 6 8 5 7 rfl m p u v j)
  (fun v=>b e 3 7 (fun x=>b e 1 8 (fun y=>w e s 1 3 7 4 8 rfl q x j o y)
  (fun y=>b e 1 7 (fun A=>w e s 0 2 7 1 3 rfl z h A q a)
  (fun A=>w e s 1 7 5 2 8 rfl A v d c y)))
  (fun x=>w e s 2 5 7 3 6 rfl d v x t g)))
  (fun u=>w e s 2 5 8 3 6 rfl d u r t g))))
  (fun q=>b e 3 6 (fun r=>b e 0 7 (fun t=>w e s 0 3 6 4 7 rfl a r m j t)
  (fun t=>b e 5 7 (fun u=>b e 3 5 (fun v=>w e s 0 2 7 5 3 rfl z h u v a)
  (fun v=>b e 1 8 (fun x=>b e 1 5 (fun y=>w e s 1 5 7 4 8 rfl y u j o x)
  (fun y=>b e 3 8 (fun A=>w e s 1 4 6 3 8 rfl i m r A x)
  (fun A=>w e s 1 3 8 2 5 rfl q A c d y)))
  (fun x=>w e s 1 3 5 2 8 rfl q v d c x)))
  (fun u=>w e s 0 4 2 5 7 rfl l f d u t)))
  (fun r=>b e 1 8 (fun t=>b e 1 7 (fun u=>w e s 1 7 4 6 8 rfl u j m p t)
  (fun u=>b e 1 5 (fun v=>b e 5 7 (fun x=>w e s 1 5 7 4 8 rfl v x j o t)
  (fun x=>b e 3 7 (fun y=>b e 3 8 (fun A=>w e s 1 4 7 3 8 rfl i j y A t)
  (fun A=>b e 5 8 (fun B=>w e s 1 4 6 8 5 rfl i m p B v)
  (fun B=>w e s 1 3 8 5 7 rfl q A B x u)))
  (fun y=>w e s 2 5 7 3 6 rfl d x y r g)))
  (fun v=>w e s 1 3 6 2 5 rfl q r g d v)))
  (fun t=>w e s 1 3 6 2 8 rfl q r g c t))))
  (fun p=>w e s 0 4 2 8 6 rfl l f c p n))
  (fun o=>w e s 0 4 8 2 6 rfl l o c g n)))
  (fun m=>b e 0 5 (fun n=>b e 1 6 (fun o=>b e 3 6 (fun p=>b e 3 7 (fun q=>w e s 1 4 7 3 6 rfl i j q p o)
  (fun q=>b e 1 5 (fun r=>w e s 0 3 6 1 5 rfl a p o r n)
  (fun r=>b e 5 8 (fun t=>b e 6 8 (fun u=>w e s 0 3 6 8 5 rfl a p u t n)
  (fun u=>b e 1 8 (fun v=>b e 3 5 (fun x=>w e s 1 6 3 5 8 rfl o p x t v)
  (fun x=>b e 3 8 (fun y=>b e 0 6 (fun A=>w e s 0 3 8 1 6 rfl a y v o A)
  (fun A=>w e s 0 4 2 8 6 rfl l f c u A))
  (fun y=>w e s 2 5 3 8 6 rfl d x y u g)))
  (fun v=>w e s 1 5 2 6 8 rfl r d g u v)))
  (fun t=>b e 4 8 (fun u=>b e 6 8 (fun v=>b e 1 7 (fun x=>w e s 1 6 8 4 7 rfl o v u j x)
  (fun x=>b e 3 8 (fun y=>w e s 1 4 8 3 6 rfl i u y p o)
  (fun y=>w e s 1 5 8 3 7 rfl r t y q x)))
  (fun v=>w e s 2 4 6 8 5 rfl f m v t d))
  (fun u=>w e s 2 5 8 4 6 rfl d t u m g)))))
  (fun p=>b e 3 5 (fun q=>b e 5 7 (fun r=>w e s 0 2 7 5 3 rfl z h r q a)
  (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 5 rfl z h t q n)
  (fun t=>w e s 2 5 7 3 6 rfl d r t p g)))
  (fun q=>w e s 2 4 6 3 5 rfl f m p q d)))
  (fun o=>b e 1 5 (fun p=>b e 0 7 (fun q=>w e s 0 5 1 4 7 rfl n p i j q)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 5 rfl z h r p n)
  (fun r=>w e s 0 4 6 1 7 rfl l m o r q)))
  (fun p=>w e s 1 5 2 4 6 rfl p d f m o)))
  (fun n=>w e s 0 4 6 2 5 rfl l m g d n))))
  (fun j=>b e 1 7 (fun l=>b e 0 4 (fun m=>w e s 0 2 7 1 4 rfl z h l i m)
  (fun m=>b e 1 3 (fun n=>w e s 0 2 7 1 3 rfl z h l n a)
  (fun n=>b e 3 6 (fun o=>b e 1 6 (fun p=>b e 0 7 (fun q=>w e s 0 3 6 1 7 rfl a o p l q)
  (fun q=>b e 0 6 (fun r=>w e s 0 2 7 1 6 rfl z h l p r)
  (fun r=>w e s 0 6 2 4 7 rfl r g f j q)))
  (fun p=>b e 3 5 (fun q=>b e 5 7 (fun r=>w e s 0 2 7 5 3 rfl z h r q a)
  (fun r=>b e 4 8 (fun t=>b e 4 6 (fun u=>b e 5 8 (fun v=>w e s 3 5 8 4 6 rfl q v t u o)
  (fun v=>w e s 2 4 7 5 8 rfl f j r v c))
  (fun u=>w e s 2 5 7 4 6 rfl d r j u g))
  (fun t=>w e s 2 5 7 4 8 rfl d r j t c)))
  (fun q=>w e s 1 3 5 2 6 rfl n q d g p)))
  (fun o=>b e 1 5 (fun p=>b e 0 5 (fun q=>w e s 0 2 7 1 5 rfl z h l p q)
  (fun q=>b e 0 7 (fun r=>b e 5 8 (fun t=>b e 4 6 (fun u=>b e 3 5 (fun v=>w e s 0 3 5 1 7 rfl a v p l r)
  (fun v=>b e 6 8 (fun x=>w e s 1 4 6 8 5 rfl i u x t p)
  (fun x=>w e s 2 5 3 6 8 rfl d v o x c)))
  (fun u=>w e s 0 4 6 2 5 rfl m u g d q))
  (fun t=>w e s 0 4 2 8 5 rfl m f c t q))
  (fun r=>w e s 0 5 2 4 7 rfl q d f j r)))
  (fun p=>w e s 1 3 6 2 5 rfl n o g d p)))))
  (fun l=>b e 1 8 (fun m=>b e 1 6 (fun n=>b e 1 5 (fun o=>b e 3 6 (fun p=>b e 0 5 (fun q=>w e s 0 3 6 1 5 rfl a p n o q)
  (fun q=>b e 0 4 (fun r=>w e s 0 3 6 1 4 rfl a p n i r)
  (fun r=>b e 4 8 (fun t=>b e 4 6 (fun u=>b e 5 8 (fun v=>w e s 1 5 8 4 6 rfl o v t u n)
  (fun v=>w e s 0 4 2 8 5 rfl r f c v q))
  (fun u=>w e s 0 4 6 2 5 rfl r u g d q))
  (fun t=>w e s 0 4 8 2 5 rfl r t c d q))))
  (fun p=>b e 3 7 (fun q=>b e 3 8 (fun r=>b e 5 7 (fun t=>w e s 1 5 7 3 8 rfl o t q r m)
  (fun t=>b e 4 8 (fun u=>b e 4 6 (fun v=>b e 5 8 (fun x=>w e s 1 5 8 4 6 rfl o x u v n)
  (fun x=>w e s 2 4 7 5 8 rfl f j t x c))
  (fun v=>w e s 2 5 7 4 6 rfl d t j v g))
  (fun u=>w e s 2 5 7 4 8 rfl d t j u c)))
  (fun r=>b e 5 8 (fun t=>b e 4 8 (fun u=>b e 4 6 (fun v=>w e s 1 5 8 4 6 rfl o t u v n)
  (fun v=>w e s 2 4 6 3 8 rfl f v p r c))
  (fun u=>w e s 2 4 8 3 6 rfl f u r p g))
  (fun t=>w e s 2 5 8 3 6 rfl d t r p g)))
  (fun q=>w e s 2 4 7 3 6 rfl f j q p g)))
  (fun o=>w e s 1 5 2 4 7 rfl o d f j l))
  (fun n=>w e s 1 6 2 4 7 rfl n g f j l))
  (fun m=>w e s 1 7 4 2 8 rfl l j f c m))))
  (fun i=>b e 1 5 (fun j=>b e 1 6 (fun l=>b e 0 6 (fun m=>b e 3 5 (fun n=>w e s 0 3 5 1 6 rfl a n j l m)
  (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 3 rfl z h p o a)
  (fun p=>b e 5 7 (fun q=>b e 3 6 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 6 rfl z h t r m)
  (fun t=>b e 4 7 (fun u=>b e 4 6 (fun v=>w e s 0 2 7 4 6 rfl z h u v m)
  (fun v=>b e 1 8 (fun x=>b e 4 8 (fun y=>w e s 1 5 7 4 8 rfl j q u y x)
  (fun y=>b e 3 8 (fun A=>w e s 0 3 8 1 6 rfl a A x l m)
  (fun A=>w e s 1 4 8 3 7 rfl i y A t p)))
  (fun x=>w e s 1 4 6 2 8 rfl i v g c x)))
  (fun u=>w e s 2 4 7 3 5 rfl f u t n d)))
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>b e 4 7 (fun v=>w e s 0 2 7 4 6 rfl z h v u m)
  (fun v=>b e 1 8 (fun x=>w e s 0 3 1 8 6 rfl a o x t m)
  (fun x=>w e s 1 7 4 2 8 rfl p v f c x)))
  (fun u=>w e s 2 4 6 3 5 rfl f u r n d))
  (fun t=>w e s 2 5 3 6 8 rfl d n r t c)))
  (fun q=>w e s 1 4 2 5 7 rfl i f d q p)))
  (fun o=>w e s 1 3 5 2 4 rfl o n d f i)))
  (fun m=>b e 3 6 (fun n=>b e 0 5 (fun o=>w e s 0 3 6 1 5 rfl a n l j o)
  (fun o=>b e 5 8 (fun p=>b e 3 8 (fun q=>w e s 1 5 8 3 6 rfl j p q n l)
  (fun q=>b e 1 3 (fun r=>b e 6 8 (fun t=>w e s 1 3 6 8 5 rfl r n t p j)
  (fun t=>w e s 0 5 2 8 6 rfl o d c t m))
  (fun r=>w e s 1 3 8 2 4 rfl r q c f i)))
  (fun p=>w e s 0 5 8 2 6 rfl o p c g m)))
  (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 3 rfl z h p o a)
  (fun p=>b e 5 7 (fun q=>b e 0 7 (fun r=>w e s 0 3 1 5 7 rfl a o j q r)
  (fun r=>b e 4 6 (fun t=>b e 4 7 (fun u=>w e s 1 5 7 4 6 rfl j q u t l)
  (fun u=>w e s 0 6 2 4 7 rfl m g f u r))
  (fun t=>w e s 0 6 4 1 7 rfl m t i p r)))
  (fun q=>w e s 1 4 2 5 7 rfl i f d q p)))
  (fun o=>w e s 1 3 6 2 4 rfl o n g f i))))
  (fun l=>b e 4 8 (fun m=>b e 6 8 (fun n=>b e 4 7 (fun o=>b e 1 3 (fun p=>b e 1 7 (fun q=>w e s 0 2 7 1 3 rfl z h q p a)
  (fun q=>b e 5 7 (fun r=>b e 1 8 (fun t=>w e s 1 5 7 4 8 rfl j r o m t)
  (fun t=>b e 4 6 (fun u=>b e 5 8 (fun v=>w e s 4 6 8 5 7 rfl u n v r o)
  (fun v=>w e s 1 4 2 5 8 rfl i f d v t))
  (fun u=>w e s 1 4 6 2 8 rfl i u g c t)))
  (fun r=>w e s 1 4 2 5 7 rfl i f d r q)))
  (fun p=>b e 3 6 (fun q=>b e 3 7 (fun r=>w e s 3 6 8 4 7 rfl q n m o r)
  (fun r=>b e 3 5 (fun t=>b e 5 7 (fun u=>w e s 0 2 7 5 3 rfl z h u t a)
  (fun u=>b e 1 7 (fun v=>b e 5 8 (fun x=>w e s 1 5 8 4 7 rfl j x m o v)
  (fun x=>b e 1 8 (fun y=>w e s 1 5 3 6 8 rfl j t q n y)
  (fun y=>w e s 1 3 7 5 8 rfl p r u x y)))
  (fun v=>w e s 1 4 2 5 7 rfl i f d u v)))
  (fun t=>w e s 1 3 5 2 4 rfl p t d f i)))
  (fun q=>w e s 1 3 6 2 4 rfl p q g f i)))
  (fun o=>b e 1 7 (fun p=>b e 0 5 (fun q=>w e s 0 2 7 1 5 rfl z h p j q)
  (fun q=>b e 0 7 (fun r=>b e 3 5 (fun t=>w e s 0 3 5 1 7 rfl a t j p r)
  (fun t=>b e 1 3 (fun u=>w e s 0 2 7 1 3 rfl z h p u a)
  (fun u=>w e s 1 3 5 2 4 rfl u t d f i)))
  (fun r=>w e s 0 5 2 4 7 rfl q d f o r)))
  (fun p=>w e s 1 6 2 4 7 rfl l g f o p)))
  (fun n=>w e s 1 4 2 8 6 rfl i f c n l))
  (fun m=>w e s 1 4 8 2 6 rfl i m c g l)))
  (fun j=>b e 4 8 (fun l=>b e 4 6 (fun m=>b e 5 8 (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 3 rfl z h p o a)
  (fun p=>b e 4 7 (fun q=>b e 5 7 (fun r=>b e 6 8 (fun t=>w e s 4 6 8 5 7 rfl m t n r q)
  (fun t=>b e 1 6 (fun u=>b e 3 8 (fun v=>w e s 1 3 8 4 6 rfl o v l m u)
  (fun v=>b e 3 5 (fun x=>w e s 0 2 7 5 3 rfl z h r x a)
  (fun x=>w e s 2 5 3 8 6 rfl d x v t g)))
  (fun u=>w e s 1 4 2 8 6 rfl i f c t u)))
  (fun r=>w e s 1 4 2 5 7 rfl i f d r p))
  (fun q=>w e s 1 5 2 4 7 rfl j d f q p)))
  (fun o=>b e 3 6 (fun p=>b e 3 5 (fun q=>w e s 3 5 8 4 6 rfl q n l m p)
  (fun q=>w e s 1 3 5 2 4 rfl o q d f i))
  (fun p=>w e s 1 3 6 2 4 rfl o p g f i)))
  (fun n=>w e s 1 4 2 8 5 rfl i f c n j))
  (fun m=>w e s 1 4 6 2 5 rfl i m g d j))
  (fun l=>w e s 1 4 8 2 5 rfl i l c d j))))
  (fun h=>b e 4 7 (fun i=>b e 1 3 (fun j=>b e 4 6 (fun l=>b e 5 7 (fun m=>b e 5 8 (fun n=>b e 6 8 (fun o=>w e s 4 6 8 5 7 rfl l o n m i)
  (fun o=>b e 4 8 (fun p=>b e 1 7 (fun q=>b e 1 5 (fun r=>w e s 1 5 8 4 7 rfl r n p i q)
  (fun r=>b e 1 6 (fun t=>b e 3 8 (fun u=>w e s 1 3 8 4 6 rfl j u p l t)
  (fun u=>b e 3 7 (fun v=>w e s 1 3 7 4 6 rfl j v i l t)
  (fun v=>w e s 2 6 8 3 7 rfl g o u v h)))
  (fun t=>w e s 1 5 2 8 6 rfl r d c o t)))
  (fun q=>b e 1 6 (fun r=>b e 3 8 (fun t=>w e s 1 3 8 4 6 rfl j t p l r)
  (fun t=>b e 3 7 (fun u=>w e s 1 3 7 4 6 rfl j u i l r)
  (fun u=>w e s 2 6 8 3 7 rfl g o t u h)))
  (fun r=>w e s 1 6 8 2 7 rfl r o c h q)))
  (fun p=>b e 1 4 (fun q=>b e 1 8 (fun r=>w e s 1 4 7 5 8 rfl q i m n r)
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 1 5 7 4 6 rfl u m i l t)
  (fun u=>w e s 1 5 2 4 8 rfl u d f p r))
  (fun t=>w e s 1 6 2 4 8 rfl t g f p r)))
  (fun q=>b e 1 6 (fun r=>b e 1 5 (fun t=>w e s 1 5 7 4 6 rfl t m i l r)
  (fun t=>w e s 1 4 8 2 5 rfl q p c d t))
  (fun r=>w e s 1 4 2 8 6 rfl q f c o r)))))
  (fun n=>b e 1 7 (fun o=>b e 3 6 (fun p=>w e s 1 3 6 4 7 rfl j p l i o)
  (fun p=>b e 3 5 (fun q=>b e 3 8 (fun r=>b e 4 8 (fun t=>w e s 1 3 8 4 7 rfl j r t i o)
  (fun t=>b e 1 8 (fun u=>w e s 1 7 5 3 8 rfl o m q r u)
  (fun u=>b e 1 6 (fun v=>b e 1 5 (fun x=>w e s 1 5 7 4 6 rfl x m i l v)
  (fun x=>w e s 1 5 2 4 8 rfl x d f t u))
  (fun v=>w e s 1 6 2 4 8 rfl v g f t u))))
  (fun r=>w e s 2 5 8 3 6 rfl d n r p g))
  (fun q=>w e s 2 6 3 5 8 rfl g p q n c)))
  (fun o=>b e 1 8 (fun p=>b e 1 5 (fun q=>b e 4 8 (fun r=>w e s 1 5 7 4 8 rfl q m i r p)
  (fun r=>b e 1 6 (fun t=>w e s 1 5 7 4 6 rfl q m i l t)
  (fun t=>b e 6 8 (fun u=>b e 1 4 (fun v=>b e 3 8 (fun x=>w e s 1 3 8 6 4 rfl j x u l v)
  (fun x=>b e 3 5 (fun y=>w e s 1 3 5 7 4 rfl j y m i v)
  (fun y=>w e s 2 4 8 3 5 rfl f r x y d)))
  (fun v=>w e s 1 4 8 2 6 rfl v r c g t))
  (fun u=>w e s 1 6 8 2 7 rfl t u c h o))))
  (fun q=>w e s 1 5 8 2 7 rfl q n c h o))
  (fun p=>w e s 1 7 2 5 8 rfl o h d n p))))
  (fun m=>b e 4 8 (fun n=>b e 6 8 (fun o=>b e 3 6 (fun p=>b e 1 4 (fun q=>w e s 1 3 6 8 4 rfl j p o n q)
  (fun q=>b e 1 7 (fun r=>w e s 1 3 6 4 7 rfl j p l i r)
  (fun r=>w e s 1 4 2 5 7 rfl q f d m r)))
  (fun p=>b e 3 5 (fun q=>b e 3 7 (fun r=>b e 3 8 (fun t=>w e s 3 7 4 6 8 rfl r i l o t)
  (fun t=>b e 5 8 (fun u=>w e s 3 5 8 4 7 rfl q u n i r)
  (fun u=>w e s 2 5 8 3 6 rfl d u t p g)))
  (fun r=>w e s 2 5 7 3 6 rfl d m r p g))
  (fun q=>w e s 2 6 3 5 7 rfl g p q m h)))
  (fun o=>b e 5 8 (fun p=>b e 0 6 (fun q=>b e 0 5 (fun r=>w e s 0 5 8 4 6 rfl r p n l q)
  (fun r=>b e 0 4 (fun t=>b e 3 8 (fun u=>w e s 0 3 8 4 6 rfl a u n l q)
  (fun u=>b e 3 5 (fun v=>w e s 0 3 5 8 4 rfl a v p n t)
  (fun v=>w e s 2 5 3 8 6 rfl d v u o g)))
  (fun t=>w e s 0 4 2 7 5 rfl t f h m r)))
  (fun q=>b e 0 7 (fun r=>b e 0 5 (fun t=>w e s 0 5 8 4 7 rfl t p n i r)
  (fun t=>w e s 0 5 2 8 6 rfl t d c o q))
  (fun r=>w e s 0 6 2 5 7 rfl q g d m r)))
  (fun p=>w e s 2 6 8 5 7 rfl g o p m h)))
  (fun n=>b e 1 4 (fun o=>b e 0 7 (fun p=>w e s 0 3 1 4 7 rfl a j o i p)
  (fun p=>b e 0 6 (fun q=>w e s 0 3 1 4 6 rfl a j o l q)
  (fun q=>w e s 0 6 2 5 7 rfl q g d m p)))
  (fun o=>b e 1 7 (fun p=>b e 1 6 (fun q=>b e 3 7 (fun r=>w e s 1 3 7 4 6 rfl j r i l q)
  (fun r=>b e 3 6 (fun t=>w e s 1 3 6 4 7 rfl j t l i p)
  (fun t=>w e s 2 5 7 3 6 rfl d m r t g)))
  (fun q=>w e s 1 4 8 2 6 rfl o n c g q))
  (fun p=>w e s 1 4 2 5 7 rfl o f d m p)))))
  (fun l=>b e 5 8 (fun m=>b e 1 4 (fun n=>b e 0 7 (fun o=>w e s 0 3 1 4 7 rfl a j n i o)
  (fun o=>b e 0 6 (fun p=>b e 0 4 (fun q=>b e 3 6 (fun r=>w e s 0 4 1 3 6 rfl q n j r p)
  (fun r=>b e 3 8 (fun t=>b e 3 5 (fun u=>b e 4 8 (fun v=>w e s 0 3 5 8 4 rfl a u m v q)
  (fun v=>b e 1 8 (fun x=>w e s 0 3 8 1 4 rfl a t x n q)
  (fun x=>b e 1 7 (fun y=>w e s 0 3 1 7 4 rfl a j y i q)
  (fun y=>w e s 1 7 2 4 8 rfl y h f v x))))
  (fun u=>w e s 2 4 6 3 5 rfl f l r u d))
  (fun t=>w e s 2 4 6 3 8 rfl f l r t c)))
  (fun q=>w e s 0 4 6 2 7 rfl q l g h o))
  (fun p=>w e s 0 6 4 2 7 rfl p l f h o)))
  (fun n=>b e 1 8 (fun o=>b e 1 7 (fun p=>b e 0 5 (fun q=>w e s 0 3 1 8 5 rfl a j o m q)
  (fun q=>b e 0 4 (fun r=>w e s 0 3 1 7 4 rfl a j p i r)
  (fun r=>w e s 0 4 6 2 5 rfl r l g d q)))
  (fun p=>w e s 1 4 6 2 7 rfl n l g h p))
  (fun o=>w e s 1 4 6 2 8 rfl n l g c o)))
  (fun m=>b e 4 8 (fun n=>b e 6 8 (fun o=>b e 1 7 (fun p=>b e 1 6 (fun q=>w e s 1 6 8 4 7 rfl q o n i p)
  (fun q=>b e 1 8 (fun r=>b e 1 5 (fun t=>b e 5 7 (fun u=>w e s 1 5 7 4 8 rfl t u i n r)
  (fun u=>b e 3 8 (fun v=>w e s 1 3 8 4 7 rfl j v n i p)
  (fun v=>b e 3 7 (fun x=>w e s 1 3 7 4 8 rfl j x i n r)
  (fun x=>w e s 2 5 7 3 8 rfl d u x v c))))
  (fun t=>w e s 1 5 2 4 6 rfl t d f l q))
  (fun r=>w e s 1 6 2 5 8 rfl q g d m r)))
  (fun p=>b e 1 8 (fun q=>b e 1 5 (fun r=>b e 5 7 (fun t=>w e s 1 5 7 4 8 rfl r t i n q)
  (fun t=>b e 1 4 (fun u=>b e 3 7 (fun v=>w e s 1 3 7 4 8 rfl j v i n q)
  (fun v=>b e 3 5 (fun x=>b e 3 8 (fun y=>w e s 1 4 8 3 5 rfl u n y x r)
  (fun y=>w e s 2 5 7 3 8 rfl d t v y c))
  (fun x=>w e s 2 7 3 5 8 rfl h v x m c)))
  (fun u=>w e s 1 4 2 5 7 rfl u f d t p)))
  (fun r=>w e s 1 5 8 2 7 rfl r m c h p))
  (fun q=>w e s 1 7 2 5 8 rfl p h d m q)))
  (fun o=>w e s 2 4 6 8 5 rfl f l o m d))
  (fun n=>w e s 2 5 8 4 6 rfl d m n l g))))
  (fun j=>b e 1 4 (fun l=>b e 3 6 (fun m=>b e 1 6 (fun n=>b e 3 7 (fun o=>w e s 1 4 7 3 6 rfl l i o m n)
  (fun o=>b e 1 8 (fun p=>b e 1 5 (fun q=>b e 0 5 (fun r=>w e s 0 3 6 1 5 rfl a m n q r)
  (fun r=>b e 0 4 (fun t=>w e s 0 3 6 1 4 rfl a m n l t)
  (fun t=>b e 4 8 (fun u=>b e 5 7 (fun v=>w e s 1 5 7 4 8 rfl q v i u p)
  (fun v=>w e s 0 4 2 7 5 rfl t f h v r))
  (fun u=>w e s 0 4 8 2 5 rfl t u c d r))))
  (fun q=>w e s 1 3 7 2 5 rfl j o h d q))
  (fun p=>w e s 1 3 7 2 8 rfl j o h c p)))
  (fun n=>b e 3 8 (fun o=>b e 3 7 (fun p=>b e 1 8 (fun q=>w e s 1 4 7 3 8 rfl l i p o q)
  (fun q=>b e 4 6 (fun r=>b e 6 8 (fun t=>w e s 3 7 4 6 8 rfl p i r t o)
  (fun t=>b e 1 7 (fun u=>w e s 1 4 6 3 7 rfl l r m p u)
  (fun u=>w e s 1 6 8 2 7 rfl n t c h u)))
  (fun r=>w e s 1 6 4 2 8 rfl n r f c q)))
  (fun p=>w e s 1 3 7 2 6 rfl j p h g n))
  (fun o=>w e s 1 3 8 2 6 rfl j o c g n)))
  (fun m=>b e 1 8 (fun n=>b e 1 7 (fun o=>b e 1 5 (fun p=>b e 3 8 (fun q=>b e 3 7 (fun r=>w e s 1 4 7 3 8 rfl l i r q n)
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>w e s 1 7 4 6 8 rfl o i u t n)
  (fun u=>w e s 2 4 6 3 7 rfl f u m r h))
  (fun t=>w e s 2 7 3 6 8 rfl h r m t c)))
  (fun q=>b e 5 8 (fun r=>b e 4 8 (fun t=>w e s 1 5 8 4 7 rfl p r t i o)
  (fun t=>w e s 2 4 8 3 6 rfl f t q m g))
  (fun r=>w e s 2 5 8 3 6 rfl d r q m g)))
  (fun p=>w e s 1 3 6 2 5 rfl j m g d p))
  (fun o=>w e s 1 3 6 2 7 rfl j m g h o))
  (fun n=>w e s 1 3 6 2 8 rfl j m g c n)))
  (fun l=>b e 3 8 (fun m=>b e 3 7 (fun n=>b e 3 6 (fun o=>b e 3 5 (fun p=>b e 5 8 (fun q=>b e 4 8 (fun r=>w e s 3 5 8 4 7 rfl p q r i n)
  (fun r=>b e 1 7 (fun t=>b e 1 8 (fun u=>w e s 1 7 3 5 8 rfl t n p q u)
  (fun u=>b e 1 6 (fun v=>b e 6 8 (fun x=>w e s 1 6 8 3 7 rfl v x m n t)
  (fun x=>w e s 1 4 2 6 8 rfl l f g x u))
  (fun v=>w e s 1 4 8 2 6 rfl l r c g v)))
  (fun t=>w e s 1 4 8 2 7 rfl l r c h t)))
  (fun q=>b e 1 5 (fun r=>b e 1 8 (fun t=>b e 5 7 (fun u=>w e s 1 5 7 3 8 rfl r u n m t)
  (fun u=>b e 6 8 (fun v=>w e s 1 5 3 6 8 rfl r p o v t)
  (fun v=>w e s 2 6 8 5 7 rfl g v q u h)))
  (fun t=>w e s 1 4 2 5 8 rfl l f d q t))
  (fun r=>w e s 1 4 2 8 5 rfl l f c q r)))
  (fun p=>w e s 1 3 5 2 4 rfl j p d f l))
  (fun o=>w e s 1 3 6 2 4 rfl j o g f l))
  (fun n=>w e s 1 3 7 2 4 rfl j n h f l))
  (fun m=>w e s 1 3 8 2 4 rfl j m c f l))))
  (fun i=>b e 1 4 (fun j=>b e 1 7 (fun l=>b e 3 7 (fun m=>b e 0 4 (fun n=>w e s 0 3 7 1 4 rfl a m l j n)
  (fun n=>b e 0 6 (fun o=>b e 0 5 (fun p=>b e 1 6 (fun q=>w e s 0 3 7 1 6 rfl a m l q o)
  (fun q=>b e 1 5 (fun r=>w e s 0 3 7 1 5 rfl a m l r p)
  (fun r=>b e 5 8 (fun t=>b e 6 8 (fun u=>b e 4 6 (fun v=>b e 3 5 (fun x=>w e s 0 3 5 8 6 rfl a x t u o)
  (fun x=>b e 1 3 (fun y=>w e s 0 3 1 4 6 rfl a y j v o)
  (fun y=>w e s 1 3 5 2 6 rfl y x d g q)))
  (fun v=>w e s 1 5 2 4 6 rfl r d f v q))
  (fun u=>w e s 1 5 2 8 6 rfl r d c u q))
  (fun t=>w e s 1 5 8 2 6 rfl r t c g q))))
  (fun p=>w e s 0 4 7 2 5 rfl n i h d p))
  (fun o=>w e s 0 4 7 2 6 rfl n i h g o)))
  (fun m=>b e 3 8 (fun n=>b e 3 6 (fun o=>b e 3 5 (fun p=>b e 0 4 (fun q=>b e 1 8 (fun r=>w e s 0 3 8 1 4 rfl a n r j q)
  (fun r=>b e 1 3 (fun t=>b e 0 6 (fun u=>w e s 0 4 1 3 6 rfl q j t o u)
  (fun u=>b e 0 7 (fun v=>b e 0 5 (fun x=>w e s 0 4 1 3 5 rfl q j t p x)
  (fun x=>b e 5 8 (fun y=>b e 5 7 (fun A=>w e s 0 3 8 5 7 rfl a n y A v)
  (fun A=>w e s 0 5 7 2 6 rfl x A h g u))
  (fun y=>w e s 0 5 8 2 6 rfl x y c g u)))
  (fun v=>w e s 0 6 2 4 7 rfl u g f i v)))
  (fun t=>w e s 1 3 7 2 8 rfl t m h c r)))
  (fun q=>b e 0 6 (fun r=>b e 0 5 (fun t=>b e 5 8 (fun u=>w e s 0 5 8 3 6 rfl t u n o r)
  (fun u=>b e 5 7 (fun v=>b e 1 8 (fun x=>w e s 1 7 5 3 8 rfl l v p n x)
  (fun x=>b e 1 6 (fun y=>w e s 0 5 7 1 6 rfl t v l y r)
  (fun y=>w e s 1 6 2 5 8 rfl y g d u x)))
  (fun v=>w e s 2 4 7 5 8 rfl f i v u c)))
  (fun t=>w e s 0 4 7 2 5 rfl q i h d t))
  (fun r=>w e s 0 4 7 2 6 rfl q i h g r)))
  (fun p=>w e s 2 4 7 3 5 rfl f i m p d))
  (fun o=>w e s 2 4 7 3 6 rfl f i m o g))
  (fun n=>w e s 2 4 7 3 8 rfl f i m n c)))
  (fun l=>b e 1 8 (fun m=>b e 1 6 (fun n=>b e 1 5 (fun o=>b e 3 6 (fun p=>b e 0 5 (fun q=>w e s 0 3 6 1 5 rfl a p n o q)
  (fun q=>b e 0 4 (fun r=>w e s 0 3 6 1 4 rfl a p n j r)
  (fun r=>w e s 0 4 7 2 5 rfl r i h d q)))
  (fun p=>b e 3 7 (fun q=>b e 1 3 (fun r=>b e 0 6 (fun t=>b e 0 7 (fun u=>w e s 0 6 1 3 7 rfl t n r q u)
  (fun u=>b e 0 5 (fun v=>b e 5 8 (fun x=>w e s 0 3 1 8 5 rfl a r m x v)
  (fun x=>b e 3 5 (fun y=>w e s 0 3 5 1 6 rfl a y o n t)
  (fun y=>w e s 2 6 3 5 8 rfl g p y x c)))
  (fun v=>w e s 0 5 2 4 7 rfl v d f i u)))
  (fun t=>b e 0 7 (fun u=>b e 0 5 (fun v=>w e s 0 5 1 3 7 rfl v o r q u)
  (fun v=>b e 5 7 (fun x=>w e s 0 3 1 5 7 rfl a r o x u)
  (fun x=>w e s 0 5 7 2 6 rfl v x h g t)))
  (fun u=>w e s 0 6 2 4 7 rfl t g f i u)))
  (fun r=>w e s 1 3 6 2 7 rfl r p g h l))
  (fun q=>w e s 2 4 7 3 6 rfl f i q p g)))
  (fun o=>w e s 1 5 2 4 7 rfl o d f i l))
  (fun n=>w e s 1 6 2 4 7 rfl n g f i l))
  (fun m=>w e s 1 7 4 2 8 rfl l i f c m)))
  (fun j=>b e 1 8 (fun l=>b e 1 6 (fun m=>b e 1 5 (fun n=>b e 0 5 (fun o=>b e 3 8 (fun p=>w e s 0 3 8 1 5 rfl a p l n o)
  (fun p=>b e 1 3 (fun q=>b e 5 8 (fun r=>w e s 0 3 1 8 5 rfl a q l r o)
  (fun r=>b e 3 6 (fun t=>w e s 0 3 6 1 5 rfl a t m n o)
  (fun t=>w e s 2 5 8 3 6 rfl d r p t g)))
  (fun q=>w e s 1 3 8 2 4 rfl q p c f j)))
  (fun o=>b e 0 7 (fun p=>b e 0 4 (fun q=>b e 3 8 (fun r=>b e 1 7 (fun t=>w e s 0 3 8 1 7 rfl a r l t p)
  (fun t=>b e 4 8 (fun u=>b e 5 7 (fun v=>b e 3 7 (fun x=>w e s 0 4 8 3 7 rfl q u r x p)
  (fun x=>b e 1 3 (fun y=>w e s 0 3 1 5 7 rfl a y n v p)
  (fun y=>w e s 1 3 7 2 4 rfl y x h f j)))
  (fun v=>w e s 1 4 2 5 7 rfl j f d v t))
  (fun u=>w e s 1 4 8 2 7 rfl j u c h t)))
  (fun r=>b e 3 7 (fun t=>b e 1 3 (fun u=>b e 0 6 (fun v=>w e s 0 6 1 3 7 rfl v m u t p)
  (fun v=>b e 5 7 (fun x=>w e s 0 3 1 5 7 rfl a u n x p)
  (fun x=>w e s 0 5 7 2 6 rfl o x h g v)))
  (fun u=>w e s 1 3 8 2 4 rfl u r c f j))
  (fun t=>w e s 2 4 7 3 8 rfl f i t r c)))
  (fun q=>w e s 0 4 7 2 5 rfl q i h d o))
  (fun p=>w e s 0 5 2 4 7 rfl o d f i p)))
  (fun n=>w e s 1 4 7 2 5 rfl j i h d n))
  (fun m=>w e s 1 4 7 2 6 rfl j i h g m))
  (fun l=>w e s 1 4 7 2 8 rfl j i h c l)))))))))
  (fun a=>b e 0 6 (fun c=>b e 0 5 (fun d=>b e 0 4 (fun f=>b e 0 7 (fun g=>b e 2 8 (fun h=>b e 4 8 (fun i=>b e 2 7 (fun j=>w e s 0 4 8 2 7 rfl f i h j g)
  (fun j=>b e 2 6 (fun l=>w e s 0 4 8 2 6 rfl f i h l c)
  (fun l=>b e 2 5 (fun m=>w e s 0 4 8 2 5 rfl f i h m d)
  (fun m=>b e 4 7 (fun n=>w e s 0 2 8 4 7 rfl z h i n g)
  (fun n=>b e 4 6 (fun o=>w e s 0 2 8 4 6 rfl z h i o c)
  (fun o=>b e 5 7 (fun p=>b e 5 8 (fun q=>w e s 0 2 8 5 7 rfl z h q p g)
  (fun q=>b e 1 4 (fun r=>b e 1 7 (fun t=>w e s 0 4 1 7 5 rfl f r t p d)
  (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 4 rfl z h u r f)
  (fun u=>w e s 1 7 2 5 8 rfl t j m q u)))
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 0 6 1 5 7 rfl c t u p g)
  (fun u=>w e s 1 4 6 2 5 rfl r o l m u))
  (fun t=>w e s 1 4 7 2 6 rfl r n j l t))))
  (fun p=>w e s 2 5 7 4 6 rfl m p n o l)))))))
  (fun i=>b e 1 4 (fun j=>b e 1 8 (fun l=>w e s 0 2 8 1 4 rfl z h l j f)
  (fun l=>b e 1 5 (fun m=>b e 4 7 (fun n=>w e s 0 5 1 4 7 rfl d m j n g)
  (fun n=>b e 4 6 (fun o=>w e s 0 5 1 4 6 rfl d m j o c)
  (fun o=>b e 5 7 (fun p=>w e s 0 4 1 5 7 rfl f j m p g)
  (fun p=>b e 2 5 (fun q=>w e s 0 2 5 1 4 rfl z q m j f)
  (fun q=>b e 2 6 (fun r=>b e 5 8 (fun t=>w e s 0 5 8 2 6 rfl d t h r c)
  (fun t=>b e 6 8 (fun u=>b e 2 7 (fun v=>w e s 0 6 8 2 7 rfl c u h v g)
  (fun v=>w e s 2 5 8 4 7 rfl q t i n v))
  (fun u=>w e s 4 6 8 5 7 rfl o u t p n)))
  (fun r=>w e s 2 5 7 4 6 rfl q p n o r))))))
  (fun m=>b e 2 4 (fun n=>b e 6 8 (fun o=>w e s 0 4 2 8 6 rfl f n h o c)
  (fun o=>b e 5 8 (fun p=>w e s 0 4 2 8 5 rfl f n h p d)
  (fun p=>b e 1 7 (fun q=>w e s 0 2 4 1 7 rfl z n j q g)
  (fun q=>b e 4 7 (fun r=>b e 2 6 (fun t=>w e s 0 6 2 4 7 rfl c t n r g)
  (fun t=>b e 2 7 (fun u=>b e 2 5 (fun v=>w e s 0 4 7 2 5 rfl f r u v d)
  (fun v=>w e s 1 5 2 6 8 rfl m v t o l))
  (fun u=>w e s 1 7 2 6 8 rfl q u t o l)))
  (fun r=>w e s 1 5 8 4 7 rfl m p i r q)))))
  (fun n=>b e 2 5 (fun o=>b e 6 8 (fun p=>w e s 0 5 2 8 6 rfl d o h p c)
  (fun p=>b e 3 6 (fun q=>b e 1 3 (fun r=>w e s 0 4 1 3 6 rfl f j r q c)
  (fun r=>b e 3 8 (fun t=>w e s 0 2 8 3 6 rfl z h t q c)
  (fun t=>b e 3 5 (fun u=>w e s 0 2 5 3 6 rfl z o u q c)
  (fun u=>b e 1 6 (fun v=>b e 4 7 (fun x=>w e s 0 6 1 4 7 rfl c v j x g)
  (fun x=>b e 5 7 (fun y=>b e 1 7 (fun A=>w e s 0 4 1 7 5 rfl f j A y d)
  (fun A=>w e s 1 3 8 4 7 rfl r t i x A))
  (fun y=>w e s 1 5 7 4 8 rfl m y x i l)))
  (fun v=>w e s 1 5 3 8 6 rfl m u t p v)))))
  (fun q=>b e 3 5 (fun r=>b e 1 3 (fun t=>w e s 0 4 1 3 5 rfl f j t r d)
  (fun t=>b e 4 6 (fun u=>b e 1 7 (fun v=>w e s 0 6 4 1 7 rfl c u j v g)
  (fun v=>b e 3 7 (fun x=>w e s 0 2 5 3 7 rfl z o r x g)
  (fun x=>w e s 1 7 3 6 8 rfl v x q p l)))
  (fun u=>w e s 1 3 6 4 8 rfl t q u i l)))
  (fun r=>w e s 1 5 3 6 8 rfl m r q p l))))
  (fun o=>w e s 1 5 2 4 8 rfl m o n i l)))))
  (fun j=>b e 5 8 (fun l=>b e 2 7 (fun m=>w e s 0 5 8 2 7 rfl d l h m g)
  (fun m=>b e 2 6 (fun n=>w e s 0 5 8 2 6 rfl d l h n c)
  (fun n=>b e 2 4 (fun o=>w e s 0 4 2 8 5 rfl f o h l d)
  (fun o=>b e 5 7 (fun p=>w e s 0 2 8 5 7 rfl z h l p g)
  (fun p=>b e 1 5 (fun q=>b e 1 8 (fun r=>w e s 0 2 8 1 5 rfl z h r q d)
  (fun r=>b e 1 7 (fun t=>b e 1 6 (fun u=>b e 6 8 (fun v=>b e 2 5 (fun x=>w e s 0 2 5 1 6 rfl z x q u c)
  (fun x=>b e 4 7 (fun y=>w e s 0 4 7 1 5 rfl f y t q d)
  (fun y=>b e 4 6 (fun A=>w e s 0 2 8 6 4 rfl z h v A f)
  (fun A=>w e s 2 5 7 4 6 rfl x p y A n))))
  (fun v=>w e s 1 4 2 6 8 rfl j o n v r))
  (fun u=>w e s 1 6 2 4 8 rfl u n o i r))
  (fun t=>w e s 1 7 2 4 8 rfl t m o i r)))
  (fun q=>w e s 1 4 2 7 5 rfl j o m p q))))))
  (fun l=>b e 4 7 (fun m=>b e 4 6 (fun n=>b e 5 7 (fun o=>w e s 0 5 7 4 6 rfl d o m n c)
  (fun o=>b e 1 7 (fun p=>b e 1 6 (fun q=>w e s 0 4 6 1 7 rfl f n q p g)
  (fun q=>b e 1 5 (fun r=>w e s 0 4 7 1 5 rfl f m p r d)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 4 6 rfl z t m n c)
  (fun t=>b e 2 6 (fun u=>w e s 0 2 6 4 7 rfl z u n m g)
  (fun u=>w e s 1 5 7 2 6 rfl r o t u q)))))
  (fun p=>w e s 1 4 8 5 7 rfl j i l o p)))
  (fun n=>b e 2 5 (fun o=>b e 2 4 (fun p=>w e s 0 5 2 4 7 rfl d o p m g)
  (fun p=>b e 2 7 (fun q=>w e s 0 4 7 2 5 rfl f m q o d)
  (fun q=>b e 5 7 (fun r=>w e s 0 2 5 7 4 rfl z o r m f)
  (fun r=>w e s 2 4 8 5 7 rfl p i l r q))))
  (fun o=>b e 2 6 (fun p=>b e 2 4 (fun q=>w e s 0 6 2 4 7 rfl c p q m g)
  (fun q=>b e 1 8 (fun r=>b e 2 7 (fun t=>w e s 0 4 7 2 6 rfl f m t p c)
  (fun t=>b e 1 7 (fun u=>w e s 0 2 8 1 7 rfl z h r u g)
  (fun u=>b e 1 6 (fun v=>w e s 0 2 8 1 6 rfl z h r v c)
  (fun v=>w e s 1 6 4 2 7 rfl v n q t u))))
  (fun r=>w e s 1 4 2 5 8 rfl j q o l r)))
  (fun p=>w e s 2 5 8 4 6 rfl o l i n p))))
  (fun m=>b e 3 7 (fun n=>b e 3 8 (fun o=>w e s 0 2 8 3 7 rfl z h o n g)
  (fun o=>b e 3 6 (fun p=>b e 5 7 (fun q=>w e s 0 5 7 3 6 rfl d q n p c)
  (fun q=>b e 1 7 (fun r=>b e 1 8 (fun t=>w e s 0 2 8 1 7 rfl z h t r g)
  (fun t=>w e s 1 4 7 5 8 rfl j m q l t))
  (fun r=>w e s 1 4 8 5 7 rfl j i l q r)))
  (fun p=>b e 1 6 (fun q=>b e 1 3 (fun r=>w e s 0 6 1 3 7 rfl c q r n g)
  (fun r=>b e 1 7 (fun t=>b e 6 8 (fun u=>b e 2 7 (fun v=>w e s 0 2 7 1 6 rfl z v t q c)
  (fun v=>b e 2 5 (fun x=>w e s 0 5 2 8 6 rfl d x h u c)
  (fun x=>w e s 2 5 8 4 7 rfl x l i m v)))
  (fun u=>w e s 1 3 6 8 4 rfl r p u i j))
  (fun t=>w e s 1 3 8 4 7 rfl r o i m t)))
  (fun q=>w e s 1 4 8 3 6 rfl j i o p q))))
  (fun n=>b e 3 5 (fun o=>b e 3 8 (fun p=>w e s 0 2 8 3 5 rfl z h p o d)
  (fun p=>b e 1 7 (fun q=>b e 1 8 (fun r=>w e s 0 2 8 1 7 rfl z h r q g)
  (fun r=>w e s 1 4 7 3 8 rfl j m n p r))
  (fun q=>w e s 1 4 8 3 7 rfl j i p n q)))
  (fun o=>w e s 3 5 8 4 7 rfl o l i m n)))))))
  (fun h=>b e 1 4 (fun i=>b e 1 5 (fun j=>b e 4 7 (fun l=>w e s 0 5 1 4 7 rfl d j i l g)
  (fun l=>b e 4 6 (fun m=>w e s 0 5 1 4 6 rfl d j i m c)
  (fun m=>b e 5 7 (fun n=>w e s 0 4 1 5 7 rfl f i j n g)
  (fun n=>b e 2 5 (fun o=>w e s 0 2 5 1 4 rfl z o j i f)
  (fun o=>b e 4 8 (fun p=>b e 2 6 (fun q=>b e 1 8 (fun r=>w e s 0 4 8 1 5 rfl f p r j d)
  (fun r=>b e 1 7 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 1 4 rfl z u t i f)
  (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 4 rfl z q v p f)
  (fun v=>w e s 2 7 4 6 8 rfl u l m v h)))
  (fun t=>w e s 1 7 5 2 8 rfl t n o h r)))
  (fun q=>w e s 2 5 7 4 6 rfl o n l m q))
  (fun p=>w e s 2 5 7 4 8 rfl o n l p h))))))
  (fun j=>b e 1 7 (fun l=>b e 4 6 (fun m=>w e s 0 6 4 1 7 rfl c m i l g)
  (fun m=>b e 5 7 (fun n=>w e s 0 4 1 7 5 rfl f i l n d)
  (fun n=>b e 2 7 (fun o=>w e s 0 2 7 1 4 rfl z o l i f)
  (fun o=>b e 1 8 (fun p=>b e 6 8 (fun q=>w e s 0 4 1 8 6 rfl f i p q c)
  (fun q=>b e 4 7 (fun r=>b e 1 6 (fun t=>w e s 0 4 7 1 6 rfl f r l t c)
  (fun t=>b e 5 8 (fun u=>w e s 0 4 1 8 5 rfl f i p u d)
  (fun u=>b e 4 8 (fun v=>w e s 0 4 8 1 7 rfl f v p l g)
  (fun v=>w e s 1 5 8 4 6 rfl j u v m t))))
  (fun r=>w e s 2 7 4 6 8 rfl o r m q h)))
  (fun p=>w e s 1 5 7 2 8 rfl j n o h p)))))
  (fun l=>b e 4 7 (fun m=>b e 1 6 (fun n=>w e s 0 6 1 4 7 rfl c n i m g)
  (fun n=>b e 5 8 (fun o=>b e 4 8 (fun p=>w e s 0 5 8 4 7 rfl d o p m g)
  (fun p=>b e 1 8 (fun q=>w e s 0 4 1 8 5 rfl f i q o d)
  (fun q=>b e 2 5 (fun r=>b e 2 4 (fun t=>w e s 0 5 2 4 7 rfl d r t m g)
  (fun t=>b e 2 7 (fun u=>w e s 0 4 7 2 5 rfl f m u r d)
  (fun u=>w e s 1 7 2 4 8 rfl l u t p q)))
  (fun r=>b e 5 7 (fun t=>b e 6 8 (fun u=>w e s 0 6 8 5 7 rfl c u o t g)
  (fun u=>w e s 1 5 2 8 6 rfl j r h u n))
  (fun t=>w e s 1 7 5 2 8 rfl l t r h q)))))
  (fun o=>b e 2 7 (fun p=>b e 2 6 (fun q=>w e s 0 4 7 2 6 rfl f m p q c)
  (fun q=>w e s 1 5 8 2 6 rfl j o h q n))
  (fun p=>w e s 1 5 8 2 7 rfl j o h p l))))
  (fun m=>b e 5 8 (fun n=>b e 1 8 (fun o=>w e s 0 4 1 8 5 rfl f i o n d)
  (fun o=>b e 2 4 (fun p=>b e 4 8 (fun q=>w e s 0 2 4 8 5 rfl z p q n d)
  (fun q=>b e 5 7 (fun r=>b e 6 8 (fun t=>w e s 0 6 8 5 7 rfl c t n r g)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 4 1 6 rfl z p i u c)
  (fun u=>w e s 1 6 8 4 7 rfl u t q m l)))
  (fun r=>w e s 1 5 7 4 8 rfl j r m q o)))
  (fun p=>w e s 1 7 4 2 8 rfl l m p h o)))
  (fun n=>b e 4 8 (fun o=>b e 2 7 (fun p=>b e 3 6 (fun q=>b e 3 8 (fun r=>w e s 0 4 8 3 6 rfl f o r q c)
  (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 6 rfl z p t q c)
  (fun t=>w e s 1 5 8 3 7 rfl j n r t l)))
  (fun q=>b e 2 4 (fun r=>b e 4 6 (fun t=>w e s 0 6 4 2 7 rfl c t r p g)
  (fun t=>b e 1 3 (fun u=>b e 3 5 (fun v=>w e s 0 4 1 3 5 rfl f i u v d)
  (fun v=>b e 5 7 (fun x=>w e s 0 4 2 7 5 rfl f r p x d)
  (fun x=>w e s 3 5 7 4 6 rfl v x m t q)))
  (fun u=>w e s 1 3 6 4 7 rfl u q t m l)))
  (fun r=>b e 5 7 (fun t=>b e 2 5 (fun u=>b e 2 6 (fun v=>w e s 0 5 7 2 6 rfl d t p v c)
  (fun v=>b e 3 5 (fun x=>b e 3 7 (fun y=>w e s 0 2 5 3 7 rfl z u x y g)
  (fun y=>w e s 2 4 7 3 6 rfl r m y q v))
  (fun x=>w e s 2 6 3 5 8 rfl v q x n h)))
  (fun u=>w e s 1 5 2 4 7 rfl j u r m l))
  (fun t=>w e s 2 4 7 5 8 rfl r m t n h))))
  (fun p=>w e s 1 5 8 2 7 rfl j n h p l))
  (fun o=>w e s 1 5 8 4 7 rfl j n o m l))))))
  (fun i=>b e 4 7 (fun j=>b e 4 8 (fun l=>b e 6 8 (fun m=>w e s 0 6 8 4 7 rfl c m l j g)
  (fun m=>b e 5 8 (fun n=>w e s 0 5 8 4 7 rfl d n l j g)
  (fun n=>b e 1 5 (fun o=>b e 1 8 (fun p=>w e s 0 4 8 1 5 rfl f l p o d)
  (fun p=>b e 1 7 (fun q=>w e s 0 4 7 1 5 rfl f j q o d)
  (fun q=>b e 2 5 (fun r=>b e 2 4 (fun t=>w e s 0 5 2 4 7 rfl d r t j g)
  (fun t=>b e 1 6 (fun u=>w e s 0 2 5 1 6 rfl z r o u c)
  (fun u=>w e s 1 4 2 8 6 rfl i t h m u)))
  (fun r=>b e 5 7 (fun t=>b e 2 4 (fun u=>w e s 0 2 4 7 5 rfl z u j t d)
  (fun u=>w e s 1 4 2 5 8 rfl i u r n p))
  (fun t=>w e s 1 7 5 2 8 rfl q t r h p)))))
  (fun o=>b e 4 6 (fun p=>b e 2 4 (fun q=>b e 2 7 (fun r=>w e s 0 2 7 4 6 rfl z r j p c)
  (fun r=>b e 2 6 (fun t=>w e s 0 2 6 4 7 rfl z t p j g)
  (fun t=>b e 5 7 (fun u=>w e s 0 2 4 7 5 rfl z q j u d)
  (fun u=>w e s 2 6 8 5 7 rfl t m n u r))))
  (fun q=>w e s 1 4 2 8 5 rfl i q h n o))
  (fun p=>w e s 1 4 6 8 5 rfl i p m n o)))))
  (fun l=>b e 2 5 (fun m=>b e 2 4 (fun n=>w e s 0 5 2 4 7 rfl d m n j g)
  (fun n=>b e 2 7 (fun o=>w e s 0 4 7 2 5 rfl f j o m d)
  (fun o=>b e 1 7 (fun p=>b e 1 6 (fun q=>w e s 0 4 7 1 6 rfl f j p q c)
  (fun q=>b e 2 6 (fun r=>b e 6 8 (fun t=>b e 1 8 (fun u=>w e s 0 6 8 1 7 rfl c t u p g)
  (fun u=>b e 4 6 (fun v=>w e s 0 2 6 4 7 rfl z r v j g)
  (fun v=>w e s 1 6 4 2 8 rfl q v n h u)))
  (fun t=>w e s 1 4 2 8 6 rfl i n h t q))
  (fun r=>w e s 1 4 8 2 6 rfl i l h r q)))
  (fun p=>w e s 1 4 8 2 7 rfl i l h o p))))
  (fun m=>b e 1 5 (fun n=>b e 1 7 (fun o=>w e s 0 4 7 1 5 rfl f j o n d)
  (fun o=>b e 2 7 (fun p=>b e 2 6 (fun q=>w e s 0 4 7 2 6 rfl f j p q c)
  (fun q=>b e 1 6 (fun r=>b e 5 7 (fun t=>w e s 0 6 1 5 7 rfl c r n t g)
  (fun t=>b e 1 8 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 1 6 rfl d v u r c)
  (fun v=>w e s 1 4 8 5 7 rfl i l v t o))
  (fun u=>w e s 1 7 5 2 8 rfl o t m h u)))
  (fun r=>w e s 1 4 8 2 6 rfl i l h q r)))
  (fun p=>w e s 1 4 8 2 7 rfl i l h p o)))
  (fun n=>w e s 1 4 8 2 5 rfl i l h m n))))
  (fun j=>b e 4 8 (fun l=>b e 5 8 (fun m=>b e 4 6 (fun n=>w e s 0 5 8 4 6 rfl d m l n c)
  (fun n=>b e 5 7 (fun o=>w e s 0 4 8 5 7 rfl f l m o g)
  (fun o=>b e 2 5 (fun p=>w e s 0 2 5 8 4 rfl z p m l f)
  (fun p=>b e 2 6 (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 4 rfl z q r l f)
  (fun r=>b e 2 4 (fun t=>w e s 0 2 4 8 5 rfl z t l m d)
  (fun t=>b e 1 6 (fun u=>b e 1 7 (fun v=>w e s 0 2 6 1 7 rfl z q u v g)
  (fun v=>w e s 1 4 2 5 7 rfl i t p o v))
  (fun u=>w e s 1 4 2 8 6 rfl i t h r u))))
  (fun q=>w e s 2 5 7 4 6 rfl p o j n q)))))
  (fun m=>b e 1 8 (fun n=>b e 1 7 (fun o=>w e s 0 4 8 1 7 rfl f l n o g)
  (fun o=>b e 1 6 (fun p=>w e s 0 4 8 1 6 rfl f l n p c)
  (fun p=>b e 1 5 (fun q=>w e s 0 4 8 1 5 rfl f l n q d)
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>b e 2 4 (fun u=>b e 4 6 (fun v=>w e s 0 4 6 2 7 rfl f v t r g)
  (fun v=>b e 5 7 (fun x=>w e s 0 4 2 7 5 rfl f u r x d)
  (fun x=>w e s 1 5 7 4 6 rfl q x j v p)))
  (fun u=>w e s 1 4 2 8 5 rfl i u h m q))
  (fun t=>w e s 1 5 8 2 6 rfl q m h t p))
  (fun r=>w e s 1 5 8 2 7 rfl q m h r o)))))
  (fun n=>b e 5 7 (fun o=>b e 2 7 (fun p=>b e 2 4 (fun q=>w e s 0 4 2 7 5 rfl f q p o d)
  (fun q=>b e 1 7 (fun r=>b e 1 5 (fun t=>w e s 0 2 7 1 5 rfl z p r t d)
  (fun t=>w e s 1 4 2 8 5 rfl i q h m t))
  (fun r=>w e s 1 7 4 2 8 rfl r j q h n)))
  (fun p=>w e s 1 4 7 2 8 rfl i j p h n))
  (fun o=>w e s 1 4 7 5 8 rfl i j o m n))))
  (fun l=>b e 1 7 (fun m=>b e 1 6 (fun n=>b e 4 6 (fun o=>w e s 0 4 6 1 7 rfl f o n m g)
  (fun o=>b e 2 7 (fun p=>w e s 0 2 7 1 6 rfl z p m n c)
  (fun p=>b e 6 8 (fun q=>b e 1 8 (fun r=>w e s 0 6 8 1 7 rfl c q r m g)
  (fun r=>w e s 1 4 7 2 8 rfl i j p h r))
  (fun q=>w e s 2 7 4 6 8 rfl p j o q h))))
  (fun n=>b e 2 6 (fun o=>b e 3 6 (fun p=>b e 1 3 (fun q=>w e s 0 6 3 1 7 rfl c p q m g)
  (fun q=>b e 3 7 (fun r=>w e s 0 2 6 3 7 rfl z o p r g)
  (fun r=>b e 1 8 (fun t=>b e 5 8 (fun u=>w e s 0 5 8 1 7 rfl d u t m g)
  (fun u=>b e 3 5 (fun v=>w e s 0 2 6 3 5 rfl z o p v d)
  (fun v=>w e s 1 3 5 8 4 rfl q v u l i)))
  (fun t=>w e s 1 3 7 4 8 rfl q r j l t))))
  (fun p=>b e 3 8 (fun q=>b e 3 7 (fun r=>b e 6 8 (fun t=>w e s 0 6 8 3 7 rfl c t q r g)
  (fun t=>b e 1 3 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 3 7 rfl d v q r g)
  (fun v=>b e 3 5 (fun x=>w e s 0 5 3 1 7 rfl d x u m g)
  (fun x=>b e 4 6 (fun y=>b e 2 5 (fun A=>w e s 0 4 6 2 5 rfl f y o A d)
  (fun A=>w e s 2 5 3 6 8 rfl A x p t h))
  (fun y=>w e s 3 5 8 4 6 rfl x v l y p))))
  (fun u=>w e s 1 3 6 8 4 rfl u p t l i)))
  (fun r=>w e s 1 4 7 3 6 rfl i j r p n))
  (fun q=>w e s 1 4 8 3 6 rfl i l q p n)))
  (fun o=>w e s 1 4 8 2 6 rfl i l h o n)))
  (fun m=>b e 2 7 (fun n=>b e 3 7 (fun o=>b e 3 6 (fun p=>w e s 0 2 7 3 6 rfl z n o p c)
  (fun p=>b e 3 5 (fun q=>w e s 0 2 7 3 5 rfl z n o q d)
  (fun q=>b e 5 7 (fun r=>b e 2 6 (fun t=>w e s 0 5 7 2 6 rfl d r n t c)
  (fun t=>b e 5 8 (fun u=>b e 6 8 (fun v=>w e s 0 6 8 5 7 rfl c v u r g)
  (fun v=>b e 2 5 (fun x=>b e 3 8 (fun y=>w e s 0 5 8 3 7 rfl d u y o g)
  (fun y=>b e 2 4 (fun A=>w e s 0 4 2 5 7 rfl f A x r g)
  (fun A=>w e s 2 4 8 3 6 rfl A l y p t)))
  (fun x=>w e s 2 5 3 6 8 rfl x q p v h)))
  (fun u=>w e s 2 6 3 5 8 rfl t p q u h)))
  (fun r=>b e 3 8 (fun t=>b e 5 8 (fun u=>w e s 0 5 8 3 7 rfl d u t o g)
  (fun u=>w e s 1 4 8 5 7 rfl i l u r m))
  (fun t=>w e s 3 5 7 4 8 rfl q r j l t)))))
  (fun o=>b e 3 8 (fun p=>b e 5 8 (fun q=>b e 3 6 (fun r=>w e s 0 5 8 3 6 rfl d q p r c)
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>w e s 0 4 6 8 5 rfl f u t q d)
  (fun u=>w e s 1 4 6 3 7 rfl i u r o m))
  (fun t=>w e s 3 6 8 4 7 rfl r t l j o)))
  (fun q=>b e 3 5 (fun r=>b e 5 7 (fun t=>b e 3 6 (fun u=>w e s 0 6 3 5 7 rfl c u r t g)
  (fun u=>b e 6 8 (fun v=>w e s 0 5 3 8 6 rfl d r p v c)
  (fun v=>w e s 3 6 8 4 7 rfl u v l j o)))
  (fun t=>w e s 1 4 8 5 7 rfl i l q t m))
  (fun r=>w e s 3 5 8 4 7 rfl r q l j o)))
  (fun p=>w e s 1 4 8 3 7 rfl i l p o m)))
  (fun n=>w e s 1 4 8 2 7 rfl i l h n m)))))))
  (fun g=>b e 3 6 (fun h=>b e 3 5 (fun i=>b e 4 6 (fun j=>w e s 0 4 6 3 5 rfl f j h i d)
  (fun j=>b e 2 6 (fun l=>w e s 0 2 6 3 5 rfl z l h i d)
  (fun l=>b e 2 5 (fun m=>w e s 0 2 5 3 6 rfl z m i h c)
  (fun m=>b e 1 4 (fun n=>b e 1 3 (fun o=>w e s 0 4 1 3 5 rfl f n o i d)
  (fun o=>b e 3 8 (fun p=>b e 5 8 (fun q=>w e s 0 5 8 3 6 rfl d q p h c)
  (fun q=>b e 4 8 (fun r=>w e s 0 4 8 3 5 rfl f r p i d)
  (fun r=>w e s 2 5 8 4 6 rfl m q r j l)))
  (fun p=>b e 3 7 (fun q=>b e 5 7 (fun r=>w e s 0 5 7 3 6 rfl d r q h c)
  (fun r=>b e 4 7 (fun t=>w e s 0 4 7 3 5 rfl f t q i d)
  (fun t=>w e s 2 5 7 4 6 rfl m r t j l)))
  (fun q=>b e 1 6 (fun r=>b e 1 8 (fun t=>b e 5 8 (fun u=>w e s 0 4 1 8 5 rfl f n t u d)
  (fun u=>b e 4 8 (fun v=>w e s 0 4 8 1 6 rfl f v t r c)
  (fun v=>w e s 2 5 8 4 6 rfl m u v j l)))
  (fun t=>b e 1 7 (fun u=>b e 5 7 (fun v=>w e s 0 4 1 7 5 rfl f n u v d)
  (fun v=>b e 4 7 (fun x=>w e s 0 4 7 1 6 rfl f x u r c)
  (fun x=>w e s 2 5 7 4 6 rfl m v x j l)))
  (fun u=>w e s 0 3 8 1 7 rfl a p t u g)))
  (fun r=>b e 2 8 (fun t=>b e 2 7 (fun u=>b e 1 7 (fun v=>w e s 0 2 7 1 4 rfl z u v n f)
  (fun v=>b e 1 8 (fun x=>w e s 0 2 8 1 4 rfl z t x n f)
  (fun x=>w e s 0 3 8 1 7 rfl a p x v g)))
  (fun u=>w e s 1 3 7 2 6 rfl o q u l r))
  (fun t=>w e s 1 3 8 2 6 rfl o p t l r))))))
  (fun n=>b e 1 5 (fun o=>b e 1 3 (fun p=>w e s 0 5 1 3 6 rfl d o p h c)
  (fun p=>b e 4 7 (fun q=>b e 3 7 (fun r=>w e s 0 4 7 3 5 rfl f q r i d)
  (fun r=>b e 1 7 (fun t=>w e s 0 4 7 1 5 rfl f q t o d)
  (fun t=>b e 3 8 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 3 6 rfl d v u h c)
  (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 5 rfl f x u i d)
  (fun x=>w e s 2 5 8 4 6 rfl m v x j l)))
  (fun u=>b e 4 8 (fun v=>b e 1 8 (fun x=>w e s 0 4 8 1 5 rfl f v x o d)
  (fun x=>w e s 0 3 8 1 7 rfl a u x t g))
  (fun v=>w e s 1 4 8 3 7 rfl n v u r t)))))
  (fun q=>w e s 0 3 1 4 7 rfl a p n q g)))
  (fun o=>w e s 1 4 6 2 5 rfl n j l m o))))))
  (fun i=>b e 1 5 (fun j=>b e 1 3 (fun l=>w e s 0 5 1 3 6 rfl d j l h c)
  (fun l=>b e 1 4 (fun m=>b e 4 6 (fun n=>w e s 0 5 1 4 6 rfl d j m n c)
  (fun n=>b e 2 5 (fun o=>w e s 0 2 5 1 4 rfl z o j m f)
  (fun o=>b e 2 7 (fun p=>b e 3 7 (fun q=>w e s 0 2 7 3 6 rfl z p q h c)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 4 rfl z p r m f)
  (fun r=>b e 2 4 (fun t=>w e s 0 2 4 1 5 rfl z t m j d)
  (fun t=>b e 4 7 (fun u=>b e 2 6 (fun v=>w e s 0 4 7 2 6 rfl f u p v c)
  (fun v=>b e 1 8 (fun x=>b e 5 8 (fun y=>w e s 0 4 1 8 5 rfl f m x y d)
  (fun y=>b e 4 8 (fun A=>w e s 0 4 8 1 5 rfl f A x j d)
  (fun A=>w e s 2 5 8 4 6 rfl o y A n v)))
  (fun x=>b e 5 8 (fun y=>b e 3 8 (fun A=>w e s 0 5 8 3 6 rfl d y A h c)
  (fun A=>w e s 0 3 8 1 7 rfl a A x r g))
  (fun y=>w e s 1 7 3 5 8 rfl r q i y x))))
  (fun u=>w e s 2 4 7 3 5 rfl t u q i o)))))
  (fun p=>w e s 0 3 5 2 7 rfl a i o p g))))
  (fun m=>b e 4 7 (fun n=>b e 3 7 (fun o=>w e s 0 4 7 3 6 rfl f n o h c)
  (fun o=>b e 1 7 (fun p=>w e s 0 4 7 1 5 rfl f n p j d)
  (fun p=>b e 2 5 (fun q=>b e 2 7 (fun r=>w e s 0 4 7 2 5 rfl f n r q d)
  (fun r=>b e 2 4 (fun t=>b e 5 7 (fun u=>w e s 0 2 4 7 5 rfl z t n u d)
  (fun u=>b e 5 8 (fun v=>b e 3 8 (fun x=>w e s 0 5 8 3 6 rfl d v x h c)
  (fun x=>b e 2 8 (fun y=>w e s 0 4 2 8 5 rfl f t y v d)
  (fun y=>w e s 0 3 8 2 7 rfl a x y r g)))
  (fun v=>b e 2 8 (fun x=>b e 1 8 (fun y=>w e s 0 2 8 1 5 rfl z x y j d)
  (fun y=>w e s 1 3 7 5 8 rfl l o u v y))
  (fun x=>w e s 2 7 3 5 8 rfl r o i v x))))
  (fun t=>w e s 1 3 7 2 4 rfl l o r t m)))
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>w e s 0 4 7 2 6 rfl f n r t c)
  (fun t=>b e 1 6 (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>w e s 0 5 8 1 6 rfl d x v u c)
  (fun x=>b e 4 8 (fun y=>w e s 0 4 8 1 5 rfl f y v j d)
  (fun y=>w e s 1 3 5 8 4 rfl l i x y m)))
  (fun v=>b e 3 8 (fun x=>b e 2 8 (fun y=>w e s 0 2 8 3 6 rfl z y x h c)
  (fun y=>w e s 1 3 5 2 8 rfl l i q y v))
  (fun x=>w e s 0 3 8 1 7 rfl a x v p g)))
  (fun u=>w e s 1 3 5 2 6 rfl l i q t u)))
  (fun r=>w e s 0 3 5 2 7 rfl a i q r g)))))
  (fun n=>w e s 0 3 1 4 7 rfl a l m n g))))
  (fun j=>b e 1 7 (fun l=>b e 1 4 (fun m=>b e 5 7 (fun n=>w e s 0 4 1 7 5 rfl f m l n d)
  (fun n=>b e 1 3 (fun o=>w e s 0 4 1 3 6 rfl f m o h c)
  (fun o=>w e s 0 3 1 5 7 rfl a o j n g)))
  (fun m=>b e 4 7 (fun n=>b e 3 7 (fun o=>w e s 0 4 7 3 6 rfl f n o h c)
  (fun o=>b e 1 6 (fun p=>w e s 0 4 7 1 6 rfl f n l p c)
  (fun p=>b e 2 5 (fun q=>b e 2 7 (fun r=>w e s 0 4 7 2 5 rfl f n r q d)
  (fun r=>b e 5 7 (fun t=>w e s 0 2 5 7 4 rfl z q t n f)
  (fun t=>b e 2 6 (fun u=>b e 1 3 (fun v=>b e 2 8 (fun x=>b e 1 8 (fun y=>w e s 1 3 6 2 8 rfl v h u x y)
  (fun y=>b e 3 8 (fun A=>w e s 0 2 8 3 6 rfl z x A h c)
  (fun A=>w e s 1 5 7 3 8 rfl j t o A y)))
  (fun x=>b e 3 8 (fun y=>b e 5 8 (fun A=>w e s 0 5 8 3 6 rfl d A y h c)
  (fun A=>w e s 2 7 3 5 8 rfl r o i A x))
  (fun y=>w e s 0 3 8 2 7 rfl a y x r g)))
  (fun v=>w e s 0 3 1 5 7 rfl a v j t g))
  (fun u=>w e s 1 5 7 2 6 rfl j t r u p))))
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>w e s 0 4 7 2 6 rfl f n r t c)
  (fun t=>b e 4 6 (fun u=>w e s 0 2 7 4 6 rfl z r n u c)
  (fun u=>w e s 1 4 6 2 5 rfl m u t q j)))
  (fun r=>w e s 0 3 5 2 7 rfl a i q r g)))))
  (fun n=>b e 3 7 (fun o=>b e 5 7 (fun p=>w e s 0 5 7 3 6 rfl d p o h c)
  (fun p=>b e 2 7 (fun q=>w e s 0 2 7 3 6 rfl z q o h c)
  (fun q=>b e 2 5 (fun r=>b e 2 4 (fun t=>b e 4 6 (fun u=>w e s 0 5 2 4 6 rfl d r t u c)
  (fun u=>b e 1 6 (fun v=>b e 2 8 (fun x=>b e 6 8 (fun y=>w e s 0 4 2 8 6 rfl f t x y c)
  (fun y=>b e 5 8 (fun A=>w e s 0 4 2 8 5 rfl f t x A d)
  (fun A=>w e s 1 4 6 8 5 rfl m u y A j)))
  (fun x=>b e 3 8 (fun y=>b e 6 8 (fun A=>w e s 1 6 8 3 7 rfl v A y o l)
  (fun A=>w e s 2 7 4 6 8 rfl q n u A x))
  (fun y=>w e s 0 3 8 2 7 rfl a y x q g)))
  (fun v=>w e s 1 5 7 4 6 rfl j p n u v)))
  (fun t=>w e s 1 4 2 7 5 rfl m t q p j))
  (fun r=>w e s 0 3 5 2 7 rfl a i r q g))))
  (fun o=>w e s 1 4 7 3 5 rfl m n o i j))))
  (fun l=>w e s 0 3 5 1 7 rfl a i j l g))))
  (fun h=>b e 1 6 (fun i=>b e 2 6 (fun j=>b e 1 5 (fun l=>w e s 0 2 6 1 5 rfl z j i l d)
  (fun l=>b e 1 4 (fun m=>w e s 0 2 6 1 4 rfl z j i m f)
  (fun m=>b e 4 7 (fun n=>b e 2 7 (fun o=>w e s 0 4 7 2 6 rfl f n o j c)
  (fun o=>b e 1 7 (fun p=>w e s 0 4 7 1 6 rfl f n p i c)
  (fun p=>b e 3 5 (fun q=>b e 1 3 (fun r=>w e s 0 5 3 1 6 rfl d q r i c)
  (fun r=>b e 3 7 (fun t=>w e s 0 4 7 3 5 rfl f n t q d)
  (fun t=>b e 4 6 (fun u=>b e 2 5 (fun v=>w e s 0 4 6 2 5 rfl f u j v d)
  (fun v=>w e s 1 3 7 2 5 rfl r t o v l))
  (fun u=>w e s 1 4 6 3 7 rfl m u h t p))))
  (fun q=>w e s 0 3 5 1 7 rfl a q l p g))))
  (fun n=>b e 4 6 (fun o=>b e 2 5 (fun p=>w e s 0 4 6 2 5 rfl f o j p d)
  (fun p=>b e 2 7 (fun q=>b e 1 3 (fun r=>b e 3 7 (fun t=>w e s 1 3 7 2 6 rfl r t q j i)
  (fun t=>b e 3 5 (fun u=>w e s 0 5 3 1 6 rfl d u r i c)
  (fun u=>w e s 1 4 7 3 5 rfl m n t u l)))
  (fun r=>w e s 0 3 1 4 7 rfl a r m n g))
  (fun q=>w e s 1 4 7 2 5 rfl m n q p l)))
  (fun o=>w e s 0 3 6 4 7 rfl a h o n g)))))
  (fun j=>b e 2 7 (fun l=>b e 1 7 (fun m=>w e s 0 2 7 1 6 rfl z l m i c)
  (fun m=>b e 1 8 (fun n=>b e 5 8 (fun o=>w e s 0 5 8 1 6 rfl d o n i c)
  (fun o=>b e 4 8 (fun p=>w e s 0 4 8 1 6 rfl f p n i c)
  (fun p=>b e 2 8 (fun q=>w e s 0 2 8 1 6 rfl z q n i c)
  (fun q=>b e 3 5 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 5 rfl z l t r d)
  (fun t=>b e 4 7 (fun u=>b e 2 5 (fun v=>w e s 0 4 7 2 5 rfl f u l v d)
  (fun v=>b e 4 6 (fun x=>w e s 0 2 7 4 6 rfl z l u x c)
  (fun x=>w e s 2 5 8 4 6 rfl v o p x j)))
  (fun u=>b e 6 8 (fun v=>b e 1 5 (fun x=>w e s 0 5 1 8 6 rfl d x n v c)
  (fun x=>w e s 1 5 8 4 7 rfl x o p u m))
  (fun v=>w e s 3 6 8 4 7 rfl h v p u t))))
  (fun r=>w e s 2 6 3 5 8 rfl j h r o q)))))
  (fun n=>b e 3 8 (fun o=>b e 4 6 (fun p=>b e 1 5 (fun q=>w e s 0 4 6 1 5 rfl f p i q d)
  (fun q=>b e 3 5 (fun r=>b e 6 8 (fun t=>w e s 0 5 3 8 6 rfl d r o t c)
  (fun t=>b e 3 7 (fun u=>w e s 0 2 7 3 5 rfl z l u r d)
  (fun u=>w e s 1 7 3 6 8 rfl m u h t n)))
  (fun r=>w e s 0 3 5 1 7 rfl a r q m g)))
  (fun p=>b e 4 7 (fun q=>b e 2 5 (fun r=>w e s 0 4 7 2 5 rfl f q l r d)
  (fun r=>b e 3 5 (fun t=>b e 6 8 (fun u=>w e s 0 5 3 8 6 rfl d t o u c)
  (fun u=>b e 3 7 (fun v=>w e s 0 2 7 3 5 rfl z l v t d)
  (fun v=>w e s 1 7 3 6 8 rfl m v h u n)))
  (fun t=>b e 2 4 (fun u=>b e 5 7 (fun v=>w e s 0 2 4 7 5 rfl z u q v d)
  (fun v=>b e 3 7 (fun x=>b e 4 8 (fun y=>w e s 2 4 8 3 7 rfl u y o x l)
  (fun y=>b e 5 8 (fun A=>b e 2 8 (fun B=>w e s 0 4 2 8 5 rfl f u B A d)
  (fun B=>w e s 1 7 5 2 8 rfl m v r B n))
  (fun A=>w e s 2 5 8 4 6 rfl r A y p j)))
  (fun x=>w e s 2 5 7 3 6 rfl r v x h j)))
  (fun u=>w e s 2 4 6 3 5 rfl u p h t r))))
  (fun q=>w e s 0 3 6 4 7 rfl a h p q g)))
  (fun o=>w e s 0 3 8 1 7 rfl a o n m g))))
  (fun l=>w e s 0 3 6 2 7 rfl a h j l g)))
  (fun i=>b e 1 7 (fun j=>b e 2 7 (fun l=>b e 1 5 (fun m=>w e s 0 2 7 1 5 rfl z l j m d)
  (fun m=>b e 1 4 (fun n=>w e s 0 2 7 1 4 rfl z l j n f)
  (fun n=>b e 4 7 (fun o=>b e 2 6 (fun p=>w e s 0 4 7 2 6 rfl f o l p c)
  (fun p=>b e 2 5 (fun q=>w e s 0 4 7 2 5 rfl f o l q d)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 7 4 6 rfl z l o r c)
  (fun r=>w e s 1 4 6 2 5 rfl n r p q m))))
  (fun o=>b e 3 7 (fun p=>b e 4 6 (fun q=>b e 1 3 (fun r=>b e 3 5 (fun t=>w e s 0 2 7 3 5 rfl z l p t d)
  (fun t=>b e 5 8 (fun u=>b e 4 8 (fun v=>w e s 0 5 8 4 6 rfl d u v q c)
  (fun v=>b e 3 8 (fun x=>b e 2 5 (fun y=>w e s 2 5 8 3 7 rfl y u x p l)
  (fun y=>b e 2 8 (fun A=>w e s 1 3 8 2 7 rfl r x A l j)
  (fun A=>w e s 1 4 8 2 5 rfl n v A y m)))
  (fun x=>w e s 0 3 8 4 7 rfl a x v o g)))
  (fun u=>b e 1 8 (fun v=>b e 2 8 (fun x=>w e s 1 3 7 2 8 rfl r p l x v)
  (fun x=>b e 2 6 (fun y=>b e 6 8 (fun A=>w e s 1 7 2 6 8 rfl j l y A v)
  (fun A=>b e 2 5 (fun B=>w e s 0 4 6 2 5 rfl f q y B d)
  (fun B=>w e s 1 5 2 8 6 rfl m B x A i)))
  (fun y=>w e s 1 5 8 2 6 rfl m u x y i)))
  (fun v=>w e s 1 6 3 5 8 rfl i h t u v))))
  (fun r=>w e s 0 3 1 4 7 rfl a r n o g))
  (fun q=>w e s 0 3 6 4 7 rfl a h q o g))
  (fun p=>w e s 1 4 7 3 6 rfl n o p h i)))))
  (fun l=>b e 2 6 (fun m=>b e 2 8 (fun n=>b e 5 8 (fun o=>w e s 0 5 8 2 6 rfl d o n m c)
  (fun o=>b e 4 8 (fun p=>w e s 0 4 8 2 6 rfl f p n m c)
  (fun p=>b e 4 7 (fun q=>b e 1 5 (fun r=>w e s 0 4 7 1 5 rfl f q j r d)
  (fun r=>b e 4 6 (fun t=>b e 3 8 (fun u=>b e 5 7 (fun v=>w e s 0 5 7 4 6 rfl d v q t c)
  (fun v=>b e 2 4 (fun x=>b e 3 7 (fun y=>w e s 2 4 7 3 8 rfl x q y u n)
  (fun y=>w e s 1 5 7 3 6 rfl r v y h i))
  (fun x=>w e s 2 4 8 5 7 rfl x p o v l)))
  (fun u=>w e s 1 5 8 3 6 rfl r o u h i))
  (fun t=>w e s 1 5 8 4 6 rfl r o p t i)))
  (fun q=>b e 2 5 (fun r=>b e 4 6 (fun t=>w e s 0 4 6 2 5 rfl f t m r d)
  (fun t=>w e s 0 3 6 4 7 rfl a h t q g))
  (fun r=>w e s 2 5 8 4 7 rfl r o p q l)))))
  (fun n=>b e 3 8 (fun o=>b e 6 8 (fun p=>b e 3 5 (fun q=>w e s 0 5 3 8 6 rfl d q o p c)
  (fun q=>b e 2 5 (fun r=>b e 4 6 (fun t=>w e s 0 4 6 2 5 rfl f t m r d)
  (fun t=>b e 4 7 (fun u=>b e 1 5 (fun v=>w e s 0 4 7 1 5 rfl f u j v d)
  (fun v=>b e 1 4 (fun x=>b e 1 8 (fun y=>w e s 0 4 1 8 6 rfl f x y p c)
  (fun y=>b e 5 8 (fun A=>w e s 0 2 5 8 6 rfl z r A p c)
  (fun A=>w e s 1 6 3 5 8 rfl i h q A y)))
  (fun x=>w e s 1 4 6 3 5 rfl x t h q v)))
  (fun u=>w e s 0 3 6 4 7 rfl a h t u g)))
  (fun r=>w e s 0 3 5 2 7 rfl a q r l g)))
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>b e 3 5 (fun t=>w e s 0 4 7 3 5 rfl f r q t d)
  (fun t=>b e 2 5 (fun u=>b e 1 5 (fun v=>w e s 0 4 7 1 5 rfl f r j v d)
  (fun v=>b e 1 8 (fun x=>b e 1 4 (fun y=>w e s 1 4 7 3 8 rfl y r q o x)
  (fun y=>b e 4 6 (fun A=>w e s 0 4 6 2 5 rfl f A m u d)
  (fun A=>w e s 1 4 6 3 5 rfl y A h t v)))
  (fun x=>w e s 1 5 3 6 8 rfl v t h p x)))
  (fun u=>w e s 0 3 5 2 7 rfl a t u l g)))
  (fun r=>b e 4 6 (fun t=>b e 2 5 (fun u=>w e s 0 4 6 2 5 rfl f t m u d)
  (fun u=>b e 3 5 (fun v=>b e 1 5 (fun x=>b e 5 8 (fun y=>w e s 1 5 8 3 7 rfl x y o q j)
  (fun y=>b e 4 8 (fun A=>w e s 0 4 8 3 5 rfl f A o v d)
  (fun A=>w e s 2 5 8 4 7 rfl u y A r l)))
  (fun x=>w e s 1 5 2 8 6 rfl x u n p i))
  (fun v=>w e s 0 3 5 2 7 rfl a v u l g)))
  (fun t=>w e s 0 3 6 4 7 rfl a h t r g)))
  (fun q=>w e s 2 7 3 6 8 rfl l q h p n)))
  (fun o=>w e s 0 3 8 2 7 rfl a o n l g)))
  (fun m=>w e s 0 3 6 2 7 rfl a h m l g)))
  (fun j=>w e s 0 3 6 1 7 rfl a h i j g)))))
  (fun f=>b e 0 7 (fun g=>b e 5 8 (fun h=>b e 2 8 (fun i=>b e 2 7 (fun j=>w e s 0 5 8 2 7 rfl d h i j g)
  (fun j=>b e 2 6 (fun l=>w e s 0 5 8 2 6 rfl d h i l c)
  (fun l=>b e 5 7 (fun m=>w e s 0 2 8 5 7 rfl z i h m g)
  (fun m=>b e 2 4 (fun n=>b e 1 4 (fun o=>b e 1 5 (fun p=>w e s 0 2 4 1 5 rfl z n o p d)
  (fun p=>b e 1 6 (fun q=>w e s 0 2 4 1 6 rfl z n o q c)
  (fun q=>w e s 1 5 7 2 6 rfl p m j l q)))
  (fun o=>b e 3 8 (fun p=>b e 3 6 (fun q=>w e s 0 2 8 3 6 rfl z i p q c)
  (fun q=>b e 3 5 (fun r=>w e s 0 2 8 3 5 rfl z i p r d)
  (fun r=>w e s 2 6 3 5 7 rfl l q r m j)))
  (fun p=>b e 1 8 (fun q=>b e 1 7 (fun r=>w e s 0 2 8 1 7 rfl z i q r g)
  (fun r=>b e 4 6 (fun t=>b e 1 6 (fun u=>w e s 0 2 8 1 6 rfl z i q u c)
  (fun u=>b e 2 5 (fun v=>w e s 0 5 2 4 6 rfl d v n t c)
  (fun v=>w e s 1 6 2 5 7 rfl u l v m r)))
  (fun t=>w e s 1 4 6 2 7 rfl o t l j r)))
  (fun q=>w e s 0 3 8 1 4 rfl a p q o f))))
  (fun n=>b e 3 7 (fun o=>b e 3 8 (fun p=>w e s 0 2 8 3 7 rfl z i p o g)
  (fun p=>b e 3 6 (fun q=>b e 1 8 (fun r=>b e 1 6 (fun t=>w e s 0 2 8 1 6 rfl z i r t c)
  (fun t=>b e 1 5 (fun u=>w e s 0 2 8 1 5 rfl z i r u d)
  (fun u=>w e s 1 5 7 2 6 rfl u m j l t)))
  (fun r=>b e 1 4 (fun t=>b e 4 8 (fun u=>b e 4 7 (fun v=>w e s 0 2 8 4 7 rfl z i u v g)
  (fun v=>b e 4 6 (fun x=>w e s 0 2 8 4 6 rfl z i u x c)
  (fun x=>b e 2 5 (fun y=>b e 6 8 (fun A=>w e s 0 2 5 8 6 rfl z y h A c)
  (fun A=>w e s 0 3 8 6 4 rfl a p A x f))
  (fun y=>w e s 2 5 7 4 6 rfl y m v x l))))
  (fun u=>b e 1 7 (fun v=>b e 1 6 (fun x=>b e 4 7 (fun y=>w e s 0 6 1 4 7 rfl c x t y g)
  (fun y=>b e 3 5 (fun A=>b e 2 5 (fun B=>w e s 0 2 5 3 6 rfl z B A q c)
  (fun B=>b e 4 6 (fun C=>w e s 0 6 4 1 7 rfl c C t v g)
  (fun C=>w e s 2 5 7 4 6 rfl B m y C l)))
  (fun A=>w e s 0 3 5 7 4 rfl a A m y f)))
  (fun x=>w e s 1 6 2 4 8 rfl x l n u r))
  (fun v=>w e s 1 7 2 4 8 rfl v j n u r)))
  (fun t=>w e s 0 3 8 1 4 rfl a p r t f)))
  (fun q=>w e s 0 3 6 2 4 rfl a q l n f)))
  (fun o=>w e s 0 3 7 2 4 rfl a o j n f))))))
  (fun i=>b e 2 4 (fun j=>b e 4 8 (fun l=>w e s 0 2 4 8 5 rfl z j l h d)
  (fun l=>b e 1 4 (fun m=>b e 1 7 (fun n=>w e s 0 2 4 1 7 rfl z j m n g)
  (fun n=>b e 1 6 (fun o=>w e s 0 2 4 1 6 rfl z j m o c)
  (fun o=>b e 1 5 (fun p=>w e s 0 2 4 1 5 rfl z j m p d)
  (fun p=>b e 6 8 (fun q=>b e 5 7 (fun r=>w e s 0 6 8 5 7 rfl c q h r g)
  (fun r=>b e 2 6 (fun t=>w e s 0 2 6 8 5 rfl z t q h d)
  (fun t=>b e 2 5 (fun u=>w e s 0 2 5 8 6 rfl z u h q c)
  (fun u=>w e s 1 6 2 5 7 rfl o t u r n))))
  (fun q=>b e 4 7 (fun r=>b e 2 5 (fun t=>w e s 0 5 2 4 7 rfl d t j r g)
  (fun t=>w e s 1 5 2 8 6 rfl p t i q o))
  (fun r=>w e s 1 6 8 4 7 rfl o q l r n))))))
  (fun m=>b e 3 6 (fun n=>b e 3 8 (fun o=>w e s 0 5 8 3 6 rfl d h o n c)
  (fun o=>b e 1 8 (fun p=>b e 1 7 (fun q=>w e s 0 5 8 1 7 rfl d h p q g)
  (fun q=>b e 3 7 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 3 6 rfl z t r n c)
  (fun t=>w e s 1 4 8 2 7 rfl m l i t q))
  (fun r=>w e s 0 3 7 1 4 rfl a r q m f)))
  (fun p=>w e s 0 3 8 1 4 rfl a o p m f)))
  (fun n=>b e 6 8 (fun o=>b e 5 7 (fun p=>w e s 0 6 8 5 7 rfl c o h p g)
  (fun p=>b e 1 6 (fun q=>b e 1 8 (fun r=>w e s 0 5 8 1 6 rfl d h r q c)
  (fun r=>b e 3 8 (fun t=>b e 3 7 (fun u=>w e s 0 5 8 3 7 rfl d h t u g)
  (fun u=>b e 3 5 (fun v=>w e s 0 5 3 8 6 rfl d v t o c)
  (fun v=>b e 1 7 (fun x=>b e 2 6 (fun y=>w e s 0 2 6 1 7 rfl z y q x g)
  (fun y=>b e 2 7 (fun A=>w e s 0 2 7 1 6 rfl z A x q c)
  (fun A=>w e s 2 6 3 5 7 rfl y n v p A)))
  (fun x=>w e s 0 3 7 1 4 rfl a u x m f))))
  (fun t=>w e s 0 3 8 1 4 rfl a t r m f)))
  (fun q=>w e s 0 3 6 1 4 rfl a n q m f)))
  (fun o=>w e s 0 3 6 8 4 rfl a n o l f)))))
  (fun j=>b e 3 8 (fun l=>b e 3 7 (fun m=>w e s 0 5 8 3 7 rfl d h l m g)
  (fun m=>b e 3 6 (fun n=>w e s 0 5 8 3 6 rfl d h l n c)
  (fun n=>b e 2 7 (fun o=>b e 2 6 (fun p=>b e 5 7 (fun q=>w e s 0 5 7 2 6 rfl d q o p c)
  (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 5 rfl z p r h d)
  (fun r=>b e 4 8 (fun t=>b e 4 7 (fun u=>w e s 0 5 8 4 7 rfl d h t u g)
  (fun u=>b e 3 5 (fun v=>b e 1 6 (fun x=>b e 1 8 (fun y=>w e s 0 5 8 1 6 rfl d h y x c)
  (fun y=>b e 1 7 (fun A=>w e s 0 2 6 1 7 rfl z p x A g)
  (fun A=>w e s 1 7 3 6 8 rfl A m n r y)))
  (fun x=>b e 1 5 (fun y=>b e 1 4 (fun A=>w e s 1 4 8 3 5 rfl A t l v y)
  (fun A=>w e s 0 3 6 1 4 rfl a n x A f))
  (fun y=>w e s 1 5 7 3 6 rfl y q m n x)))
  (fun v=>w e s 0 3 5 7 4 rfl a v q u f)))
  (fun t=>w e s 0 3 6 8 4 rfl a n r t f))))
  (fun p=>w e s 0 3 6 2 4 rfl a n p j f))
  (fun o=>w e s 0 3 7 2 4 rfl a m o j f))))
  (fun l=>w e s 0 3 8 2 4 rfl a l i j f))))
  (fun h=>b e 1 5 (fun i=>b e 1 6 (fun j=>b e 5 7 (fun l=>w e s 0 6 1 5 7 rfl c j i l g)
  (fun l=>b e 2 6 (fun m=>w e s 0 2 6 1 5 rfl z m j i d)
  (fun m=>b e 2 5 (fun n=>w e s 0 2 5 1 6 rfl z n i j c)
  (fun n=>b e 1 4 (fun o=>b e 4 7 (fun p=>w e s 0 5 1 4 7 rfl d i o p g)
  (fun p=>b e 4 6 (fun q=>w e s 0 5 1 4 6 rfl d i o q c)
  (fun q=>w e s 2 5 7 4 6 rfl n l p q m)))
  (fun o=>b e 1 7 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 1 5 rfl z q p i d)
  (fun q=>b e 6 8 (fun r=>b e 1 8 (fun t=>w e s 0 5 1 8 6 rfl d i t r c)
  (fun t=>b e 4 7 (fun u=>b e 4 8 (fun v=>w e s 0 6 8 4 7 rfl c r v u g)
  (fun v=>b e 3 8 (fun x=>b e 3 5 (fun y=>w e s 0 5 3 8 6 rfl d y x r c)
  (fun y=>w e s 0 3 5 8 4 rfl a y h v f))
  (fun x=>w e s 0 3 8 1 4 rfl a x t o f)))
  (fun u=>w e s 1 4 7 5 8 rfl o u l h t)))
  (fun r=>w e s 2 6 8 5 7 rfl m r h l q)))
  (fun p=>b e 4 8 (fun q=>b e 2 4 (fun r=>b e 3 7 (fun t=>b e 1 3 (fun u=>w e s 0 5 1 3 7 rfl d i u t g)
  (fun u=>b e 3 8 (fun v=>b e 2 7 (fun x=>w e s 2 4 8 3 7 rfl r q v t x)
  (fun x=>b e 6 8 (fun y=>w e s 0 2 4 8 6 rfl z r q y c)
  (fun y=>w e s 2 6 8 5 7 rfl m y h l x)))
  (fun v=>w e s 1 3 8 5 7 rfl u v h l p)))
  (fun t=>w e s 0 3 7 1 4 rfl a t p o f))
  (fun r=>w e s 1 4 2 5 7 rfl o r n l p))
  (fun q=>w e s 1 4 8 5 7 rfl o q h l p)))))))
  (fun j=>b e 3 6 (fun l=>b e 1 3 (fun m=>w e s 0 5 1 3 6 rfl d i m l c)
  (fun m=>b e 4 6 (fun n=>b e 1 4 (fun o=>w e s 0 5 1 4 6 rfl d i o n c)
  (fun o=>b e 3 5 (fun p=>b e 5 7 (fun q=>w e s 0 6 3 5 7 rfl c l p q g)
  (fun q=>b e 2 6 (fun r=>w e s 0 2 6 3 5 rfl z r l p d)
  (fun r=>b e 2 5 (fun t=>w e s 0 2 5 3 6 rfl z t p l c)
  (fun t=>b e 1 8 (fun u=>b e 1 7 (fun v=>b e 6 8 (fun x=>w e s 0 5 1 8 6 rfl d i u x c)
  (fun x=>b e 2 7 (fun y=>w e s 0 2 7 1 5 rfl z y v i d)
  (fun y=>w e s 2 6 8 5 7 rfl r x h q y)))
  (fun v=>w e s 1 6 2 5 7 rfl j r t q v))
  (fun u=>w e s 1 6 2 5 8 rfl j r t h u)))))
  (fun p=>b e 6 8 (fun q=>b e 4 8 (fun r=>b e 4 7 (fun t=>w e s 0 6 8 4 7 rfl c q r t g)
  (fun t=>b e 5 7 (fun u=>b e 3 7 (fun v=>w e s 0 5 7 3 6 rfl d u v l c)
  (fun v=>b e 1 8 (fun x=>w e s 0 5 1 8 6 rfl d i x q c)
  (fun x=>b e 1 7 (fun y=>b e 3 8 (fun A=>b e 2 8 (fun B=>w e s 0 2 8 3 6 rfl z B A l c)
  (fun B=>b e 2 7 (fun C=>w e s 0 2 7 1 5 rfl z C y i d)
  (fun C=>w e s 1 3 7 2 8 rfl m v C B x)))
  (fun A=>w e s 0 3 8 1 4 rfl a A x o f))
  (fun y=>w e s 0 3 1 7 4 rfl a m y t f))))
  (fun u=>w e s 0 3 5 7 4 rfl a p u t f)))
  (fun r=>w e s 0 3 5 8 4 rfl a p h r f))
  (fun q=>w e s 1 3 5 8 6 rfl m p h q j))))
  (fun n=>w e s 0 3 1 6 4 rfl a m j n f)))
  (fun l=>b e 1 4 (fun m=>b e 4 7 (fun n=>w e s 0 5 1 4 7 rfl d i m n g)
  (fun n=>b e 4 6 (fun o=>w e s 0 5 1 4 6 rfl d i m o c)
  (fun o=>b e 1 3 (fun p=>b e 3 7 (fun q=>w e s 0 5 1 3 7 rfl d i p q g)
  (fun q=>b e 2 4 (fun r=>w e s 0 2 4 1 5 rfl z r m i d)
  (fun r=>b e 2 6 (fun t=>b e 2 7 (fun u=>b e 5 7 (fun v=>w e s 0 5 7 2 6 rfl d v u t c)
  (fun v=>b e 6 8 (fun x=>b e 2 8 (fun y=>w e s 0 6 8 2 7 rfl c x y u g)
  (fun y=>w e s 2 4 7 5 8 rfl r n v h y))
  (fun x=>w e s 3 6 8 5 7 rfl l x h v q)))
  (fun u=>w e s 0 3 7 2 4 rfl a q u r f))
  (fun t=>w e s 0 3 6 2 4 rfl a l t r f))))
  (fun p=>w e s 0 3 1 6 4 rfl a p j o f))))
  (fun m=>w e s 0 3 6 1 4 rfl a l j m f))))
  (fun i=>b e 3 5 (fun j=>b e 3 6 (fun l=>b e 5 7 (fun m=>w e s 0 6 3 5 7 rfl c l j m g)
  (fun m=>b e 2 6 (fun n=>w e s 0 2 6 3 5 rfl z n l j d)
  (fun n=>b e 2 5 (fun o=>w e s 0 2 5 3 6 rfl z o j l c)
  (fun o=>b e 1 7 (fun p=>b e 1 3 (fun q=>w e s 0 5 3 1 7 rfl d j q p g)
  (fun q=>b e 2 8 (fun r=>b e 3 8 (fun t=>w e s 0 2 8 3 5 rfl z r t j d)
  (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 7 rfl z r u p g)
  (fun u=>b e 1 6 (fun v=>b e 1 4 (fun x=>b e 4 7 (fun y=>w e s 0 6 1 4 7 rfl c v x y g)
  (fun y=>b e 4 8 (fun A=>b e 4 6 (fun B=>w e s 0 2 8 4 6 rfl z r A B c)
  (fun B=>w e s 2 5 7 4 6 rfl o m y B n))
  (fun A=>w e s 0 3 1 8 4 rfl a q u A f)))
  (fun x=>w e s 0 3 8 1 4 rfl a t u x f))
  (fun v=>w e s 1 6 2 5 8 rfl v n o h u))))
  (fun r=>b e 1 6 (fun t=>b e 3 8 (fun u=>b e 6 8 (fun v=>w e s 0 5 3 8 6 rfl d j u v c)
  (fun v=>b e 2 7 (fun x=>w e s 0 2 7 1 6 rfl z x p t c)
  (fun x=>w e s 2 6 8 5 7 rfl n v h m x)))
  (fun u=>w e s 1 3 8 2 5 rfl q u r o i))
  (fun t=>w e s 1 5 8 2 6 rfl i h r n t))))
  (fun p=>b e 1 6 (fun q=>b e 1 3 (fun r=>w e s 0 5 3 1 6 rfl d j r q c)
  (fun r=>b e 3 8 (fun t=>b e 6 8 (fun u=>w e s 0 5 3 8 6 rfl d j t u c)
  (fun u=>b e 2 7 (fun v=>b e 4 7 (fun x=>b e 1 4 (fun y=>w e s 0 6 1 4 7 rfl c q y x g)
  (fun y=>b e 4 6 (fun A=>w e s 0 2 7 4 6 rfl z v x A c)
  (fun A=>w e s 1 4 6 2 5 rfl y A n o i)))
  (fun x=>w e s 0 3 1 7 4 rfl a r p x f))
  (fun v=>w e s 2 6 8 5 7 rfl n u h m v)))
  (fun t=>w e s 1 3 8 5 7 rfl r t h m p)))
  (fun q=>w e s 1 6 2 5 7 rfl q n o m p))))))
  (fun l=>b e 1 6 (fun m=>b e 1 3 (fun n=>w e s 0 5 3 1 6 rfl d j n m c)
  (fun n=>b e 6 8 (fun o=>b e 3 8 (fun p=>w e s 0 5 3 8 6 rfl d j p o c)
  (fun p=>b e 1 7 (fun q=>b e 1 8 (fun r=>w e s 0 6 8 1 7 rfl c o r q g)
  (fun r=>b e 5 7 (fun t=>w e s 0 5 7 1 6 rfl d t q m c)
  (fun t=>b e 3 7 (fun u=>b e 2 6 (fun v=>w e s 0 2 6 1 7 rfl z v m q g)
  (fun v=>b e 2 5 (fun x=>w e s 0 2 5 3 7 rfl z x j u g)
  (fun x=>w e s 1 3 6 2 5 rfl n l v x i)))
  (fun u=>w e s 1 3 7 5 8 rfl n u t h r))))
  (fun q=>b e 5 7 (fun r=>b e 4 7 (fun t=>b e 4 8 (fun u=>w e s 0 6 8 4 7 rfl c o u t g)
  (fun u=>b e 1 8 (fun v=>b e 2 8 (fun x=>w e s 0 2 8 1 6 rfl z x v m c)
  (fun x=>b e 2 4 (fun y=>w e s 0 2 4 7 5 rfl z y t r d)
  (fun y=>w e s 0 3 8 2 4 rfl a p x y f)))
  (fun v=>w e s 0 3 1 8 4 rfl a n v u f)))
  (fun t=>w e s 0 3 1 7 4 rfl a n q t f))
  (fun r=>w e s 1 3 8 5 7 rfl n p h r q))))
  (fun o=>w e s 1 3 6 8 5 rfl n l o h i)))
  (fun m=>b e 3 8 (fun n=>b e 6 8 (fun o=>w e s 0 5 3 8 6 rfl d j n o c)
  (fun o=>b e 1 3 (fun p=>b e 1 7 (fun q=>w e s 0 5 3 1 7 rfl d j p q g)
  (fun q=>b e 5 7 (fun r=>b e 2 8 (fun t=>w e s 0 2 8 3 5 rfl z t n j d)
  (fun t=>b e 2 7 (fun u=>b e 2 6 (fun v=>w e s 0 5 7 2 6 rfl d r u v c)
  (fun v=>w e s 1 5 8 2 6 rfl i h t v m))
  (fun u=>w e s 1 5 8 2 7 rfl i h t u q)))
  (fun r=>w e s 1 6 8 5 7 rfl m o h r q)))
  (fun p=>w e s 1 3 6 8 5 rfl p l o h i)))
  (fun n=>w e s 1 5 8 3 6 rfl i h n l m))))
  (fun j=>b e 4 8 (fun l=>b e 1 4 (fun m=>b e 1 6 (fun n=>b e 4 7 (fun o=>w e s 0 6 1 4 7 rfl c n m o g)
  (fun o=>b e 5 7 (fun p=>b e 1 7 (fun q=>w e s 0 5 7 1 6 rfl d p q n c)
  (fun q=>b e 1 3 (fun r=>b e 3 7 (fun t=>w e s 0 6 1 3 7 rfl c n r t g)
  (fun t=>b e 1 8 (fun u=>b e 3 8 (fun v=>b e 3 6 (fun x=>w e s 1 4 8 3 6 rfl m l v x n)
  (fun x=>b e 2 8 (fun y=>w e s 0 2 8 1 6 rfl z y u n c)
  (fun y=>b e 2 7 (fun A=>b e 2 6 (fun B=>w e s 0 5 7 2 6 rfl d p A B c)
  (fun B=>w e s 2 6 3 5 8 rfl B x j h y))
  (fun A=>w e s 1 5 8 2 7 rfl i h y A q))))
  (fun v=>w e s 1 5 8 3 7 rfl i h v t q))
  (fun u=>w e s 1 7 3 5 8 rfl q t j h u)))
  (fun r=>w e s 0 3 1 7 4 rfl a r q o f)))
  (fun p=>w e s 0 3 5 7 4 rfl a j p o f)))
  (fun n=>b e 6 8 (fun o=>b e 4 7 (fun p=>w e s 0 6 8 4 7 rfl c o l p g)
  (fun p=>b e 5 7 (fun q=>b e 2 4 (fun r=>w e s 0 2 4 8 6 rfl z r l o c)
  (fun r=>b e 2 5 (fun t=>b e 2 6 (fun u=>w e s 0 6 2 5 7 rfl c u t q g)
  (fun u=>b e 2 8 (fun v=>w e s 0 5 2 8 6 rfl d t v o c)
  (fun v=>w e s 1 5 8 2 6 rfl i h v u n)))
  (fun t=>w e s 0 3 5 2 4 rfl a j t r f)))
  (fun q=>w e s 0 3 5 7 4 rfl a j q p f)))
  (fun o=>b e 3 8 (fun p=>b e 1 3 (fun q=>b e 2 8 (fun r=>b e 2 4 (fun t=>w e s 1 3 8 2 4 rfl q p r t m)
  (fun t=>b e 2 5 (fun u=>b e 4 7 (fun v=>w e s 0 2 8 4 7 rfl z r l v g)
  (fun v=>b e 5 7 (fun x=>b e 2 6 (fun y=>w e s 0 6 2 5 7 rfl c y u x g)
  (fun y=>b e 3 6 (fun A=>w e s 0 2 8 3 6 rfl z r p A c)
  (fun A=>w e s 0 3 6 2 4 rfl a A y t f)))
  (fun x=>w e s 0 3 5 7 4 rfl a j x v f)))
  (fun u=>w e s 0 3 5 2 4 rfl a j u t f)))
  (fun r=>b e 2 6 (fun t=>b e 2 5 (fun u=>b e 5 7 (fun v=>w e s 0 6 2 5 7 rfl c t u v g)
  (fun v=>b e 1 7 (fun x=>b e 3 7 (fun y=>w e s 1 4 8 3 7 rfl m l p y x)
  (fun y=>b e 3 6 (fun A=>w e s 0 6 3 1 7 rfl c A q x g)
  (fun A=>w e s 1 5 7 3 6 rfl i v y A n)))
  (fun x=>w e s 1 6 8 5 7 rfl n o h v x)))
  (fun u=>w e s 1 5 2 8 6 rfl i u r o n))
  (fun t=>w e s 1 5 8 2 6 rfl i h r t n)))
  (fun q=>w e s 1 3 5 8 6 rfl q j h o n))
  (fun p=>w e s 1 5 3 8 6 rfl i j p o n))))
  (fun m=>w e s 0 3 5 1 4 rfl a j i m f))
  (fun l=>w e s 0 3 5 8 4 rfl a j h l f)))))
  (fun g=>b e 3 6 (fun h=>b e 3 5 (fun i=>b e 2 6 (fun j=>w e s 0 2 6 3 5 rfl z j h i d)
  (fun j=>b e 2 5 (fun l=>w e s 0 2 5 3 6 rfl z l i h c)
  (fun l=>b e 3 8 (fun m=>b e 5 8 (fun n=>w e s 0 5 8 3 6 rfl d n m h c)
  (fun n=>b e 6 8 (fun o=>w e s 0 5 3 8 6 rfl d i m o c)
  (fun o=>b e 2 8 (fun p=>w e s 0 2 8 3 5 rfl z p m i d)
  (fun p=>b e 5 7 (fun q=>b e 3 7 (fun r=>w e s 0 5 7 3 6 rfl d q r h c)
  (fun r=>b e 1 6 (fun t=>b e 1 7 (fun u=>w e s 0 5 7 1 6 rfl d q u t c)
  (fun u=>b e 1 3 (fun v=>w e s 0 5 3 1 6 rfl d i v t c)
  (fun v=>b e 1 4 (fun x=>b e 4 8 (fun y=>w e s 1 4 8 3 6 rfl x y m h t)
  (fun y=>b e 4 6 (fun A=>b e 4 7 (fun B=>w e s 0 5 7 4 6 rfl d q B A c)
  (fun B=>w e s 0 3 1 7 4 rfl a v u B f))
  (fun A=>w e s 2 5 8 4 6 rfl l n y A j)))
  (fun x=>w e s 0 3 7 1 4 rfl a r u x f))))
  (fun t=>b e 1 8 (fun u=>b e 1 7 (fun v=>w e s 1 7 5 3 8 rfl v q i m u)
  (fun v=>b e 2 7 (fun x=>b e 1 5 (fun y=>b e 1 3 (fun A=>w e s 0 5 1 3 6 rfl d y A h c)
  (fun A=>b e 4 6 (fun B=>b e 4 7 (fun C=>w e s 0 2 7 4 6 rfl z x C B c)
  (fun C=>w e s 0 3 1 7 4 rfl a A v C f))
  (fun B=>w e s 0 3 1 6 4 rfl a A t B f)))
  (fun y=>w e s 1 5 2 8 6 rfl y l p o t))
  (fun x=>w e s 1 6 8 2 7 rfl t o p x v)))
  (fun u=>w e s 1 6 2 5 8 rfl t j l n u))))
  (fun q=>b e 2 7 (fun r=>b e 4 8 (fun t=>b e 2 4 (fun u=>b e 3 7 (fun v=>w e s 0 2 7 3 5 rfl z r v i d)
  (fun v=>b e 1 6 (fun x=>b e 1 4 (fun y=>w e s 0 2 4 1 6 rfl z u y x c)
  (fun y=>b e 1 3 (fun A=>w e s 0 5 3 1 6 rfl d i A x c)
  (fun A=>w e s 0 4 1 3 7 rfl f y A v g)))
  (fun x=>b e 1 7 (fun y=>b e 1 8 (fun A=>w e s 1 7 2 4 8 rfl y r u t A)
  (fun A=>w e s 1 6 2 5 8 rfl x j l n A))
  (fun y=>w e s 1 6 2 5 7 rfl x j l q y))))
  (fun u=>w e s 0 4 2 5 7 rfl f u l q g))
  (fun t=>w e s 0 4 8 5 7 rfl f t n q g))
  (fun r=>w e s 2 6 8 5 7 rfl j o n q r))))))
  (fun m=>b e 3 7 (fun n=>b e 5 7 (fun o=>w e s 0 5 7 3 6 rfl d o n h c)
  (fun o=>b e 5 8 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 3 5 rfl z q n i d)
  (fun q=>b e 4 6 (fun r=>b e 2 8 (fun t=>b e 1 8 (fun u=>b e 1 7 (fun v=>w e s 1 7 3 5 8 rfl v n i p u)
  (fun v=>b e 1 6 (fun x=>w e s 0 2 8 1 6 rfl z t u x c)
  (fun x=>w e s 1 6 2 5 7 rfl x j l o v)))
  (fun u=>b e 1 7 (fun v=>b e 1 4 (fun x=>w e s 1 4 6 3 7 rfl x r h n v)
  (fun x=>w e s 0 3 8 1 4 rfl a m u x f))
  (fun v=>w e s 0 3 8 1 7 rfl a m u v g)))
  (fun t=>w e s 0 3 8 2 7 rfl a m t q g))
  (fun r=>w e s 0 4 6 2 7 rfl f r j q g)))
  (fun p=>w e s 0 3 8 5 7 rfl a m p o g)))
  (fun n=>b e 4 8 (fun o=>b e 4 6 (fun p=>b e 5 8 (fun q=>w e s 0 5 8 4 6 rfl d q o p c)
  (fun q=>b e 2 7 (fun r=>b e 2 8 (fun t=>w e s 0 2 8 4 6 rfl z t o p c)
  (fun t=>b e 2 4 (fun u=>b e 6 8 (fun v=>w e s 0 2 4 8 6 rfl z u o v c)
  (fun v=>b e 1 5 (fun x=>b e 1 4 (fun y=>w e s 0 2 4 1 5 rfl z u y x d)
  (fun y=>b e 1 7 (fun A=>w e s 0 2 7 1 5 rfl z r A x d)
  (fun A=>w e s 0 3 7 1 4 rfl a n A y f)))
  (fun x=>b e 1 7 (fun y=>b e 1 8 (fun A=>w e s 1 7 2 4 8 rfl y r u o A)
  (fun A=>w e s 1 5 2 6 8 rfl x l j v A))
  (fun y=>w e s 1 5 8 3 7 rfl x q m n y))))
  (fun u=>w e s 0 3 8 2 4 rfl a m t u f)))
  (fun r=>w e s 2 5 8 3 7 rfl l q m n r)))
  (fun p=>b e 2 7 (fun q=>b e 6 8 (fun r=>b e 2 4 (fun t=>w e s 0 2 4 8 6 rfl z t o r c)
  (fun t=>b e 2 8 (fun u=>b e 1 7 (fun v=>b e 1 6 (fun x=>w e s 0 2 7 1 6 rfl z q v x c)
  (fun x=>b e 1 5 (fun y=>w e s 0 2 7 1 5 rfl z q v y d)
  (fun y=>w e s 1 5 2 4 6 rfl y l t p x)))
  (fun v=>b e 1 6 (fun x=>b e 1 8 (fun y=>w e s 0 2 8 1 6 rfl z u y x c)
  (fun y=>w e s 0 3 8 1 7 rfl a m y v g))
  (fun x=>w e s 0 4 6 1 7 rfl f p x v g)))
  (fun u=>w e s 0 3 8 2 4 rfl a m u t f)))
  (fun r=>w e s 0 3 8 6 4 rfl a m r p f))
  (fun q=>w e s 0 4 6 2 7 rfl f p j q g)))
  (fun o=>w e s 0 4 8 3 7 rfl f o m n g))))))
  (fun i=>b e 1 5 (fun j=>b e 1 3 (fun l=>w e s 0 5 1 3 6 rfl d j l h c)
  (fun l=>b e 5 8 (fun m=>b e 3 8 (fun n=>w e s 0 5 8 3 6 rfl d m n h c)
  (fun n=>b e 2 7 (fun o=>b e 3 7 (fun p=>w e s 0 2 7 3 6 rfl z o p h c)
  (fun p=>b e 4 8 (fun q=>b e 4 6 (fun r=>w e s 0 5 8 4 6 rfl d m q r c)
  (fun r=>b e 6 8 (fun t=>b e 1 8 (fun u=>w e s 0 5 1 8 6 rfl d j u t c)
  (fun u=>b e 1 7 (fun v=>w e s 0 2 7 1 5 rfl z o v j d)
  (fun v=>w e s 0 3 8 1 7 rfl a n u v g)))
  (fun t=>w e s 0 3 8 6 4 rfl a n t r f)))
  (fun q=>w e s 0 4 8 3 7 rfl f q n p g)))
  (fun o=>b e 2 8 (fun p=>b e 2 6 (fun q=>w e s 0 5 8 2 6 rfl d m p q c)
  (fun q=>b e 4 6 (fun r=>b e 4 8 (fun t=>w e s 0 2 8 4 6 rfl z p t r c)
  (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 5 rfl z p u j d)
  (fun u=>w e s 0 3 1 8 4 rfl a l u t f)))
  (fun r=>w e s 0 4 6 2 7 rfl f r q o g)))
  (fun p=>w e s 0 3 8 2 7 rfl a n p o g))))
  (fun m=>b e 4 8 (fun n=>b e 2 7 (fun o=>b e 3 7 (fun p=>w e s 0 2 7 3 6 rfl z o p h c)
  (fun p=>b e 1 4 (fun q=>b e 4 6 (fun r=>w e s 0 5 1 4 6 rfl d j q r c)
  (fun r=>b e 1 6 (fun t=>b e 3 8 (fun u=>w e s 1 4 8 3 6 rfl q n u h t)
  (fun u=>b e 6 8 (fun v=>b e 1 8 (fun x=>w e s 0 5 1 8 6 rfl d j x v c)
  (fun x=>b e 1 7 (fun y=>w e s 0 2 7 1 5 rfl z o y j d)
  (fun y=>w e s 0 3 8 1 7 rfl a u x y g)))
  (fun v=>w e s 0 3 8 6 4 rfl a u v r f)))
  (fun t=>w e s 0 3 1 6 4 rfl a l t r f)))
  (fun q=>w e s 0 4 1 3 7 rfl f q l p g)))
  (fun o=>b e 2 5 (fun p=>b e 1 6 (fun q=>w e s 0 2 5 1 6 rfl z p j q c)
  (fun q=>b e 6 8 (fun r=>b e 2 8 (fun t=>w e s 0 5 2 8 6 rfl d p t r c)
  (fun t=>b e 3 7 (fun u=>b e 4 7 (fun v=>w e s 3 6 8 4 7 rfl h r n v u)
  (fun v=>b e 5 7 (fun x=>w e s 0 5 7 3 6 rfl d x u h c)
  (fun x=>w e s 0 3 5 7 4 rfl a i x v f)))
  (fun u=>w e s 2 7 3 5 8 rfl o u i m t)))
  (fun r=>w e s 1 3 5 8 6 rfl l i m r q)))
  (fun p=>w e s 0 3 5 2 7 rfl a i p o g)))
  (fun n=>w e s 0 3 5 8 4 rfl a i m n f))))
  (fun j=>b e 1 7 (fun l=>b e 1 4 (fun m=>b e 2 7 (fun n=>b e 3 7 (fun o=>w e s 0 2 7 3 6 rfl z n o h c)
  (fun o=>b e 1 6 (fun p=>w e s 0 2 7 1 6 rfl z n l p c)
  (fun p=>b e 4 8 (fun q=>b e 2 8 (fun r=>w e s 1 4 8 2 7 rfl m q r n l)
  (fun r=>b e 2 4 (fun t=>b e 6 8 (fun u=>w e s 0 2 4 8 6 rfl z t q u c)
  (fun u=>b e 3 8 (fun v=>b e 2 6 (fun x=>w e s 2 4 8 3 6 rfl t q v h x)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 4 8 5 rfl z t q y d)
  (fun y=>w e s 1 5 8 2 6 rfl j y r x p)))
  (fun v=>w e s 1 5 3 8 6 rfl j i v u p)))
  (fun t=>b e 3 8 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 3 6 rfl d v u h c)
  (fun v=>b e 2 6 (fun x=>b e 4 6 (fun y=>w e s 1 4 6 2 7 rfl m y x n l)
  (fun y=>b e 1 3 (fun A=>w e s 1 3 6 2 7 rfl A h x n l)
  (fun A=>w e s 0 3 1 6 4 rfl a A p y f)))
  (fun x=>w e s 1 5 8 2 6 rfl j v r x p)))
  (fun u=>w e s 0 3 8 2 4 rfl a u r t f))))
  (fun q=>b e 3 8 (fun r=>b e 5 8 (fun t=>w e s 0 5 8 3 6 rfl d t r h c)
  (fun t=>w e s 0 3 5 8 4 rfl a i t q f))
  (fun r=>w e s 0 4 8 3 7 rfl f q r o g)))))
  (fun n=>b e 2 5 (fun o=>b e 5 7 (fun p=>b e 2 4 (fun q=>w e s 1 4 2 5 7 rfl m q o p l)
  (fun q=>b e 3 7 (fun r=>w e s 0 5 7 3 6 rfl d p r h c)
  (fun r=>w e s 0 3 7 2 4 rfl a r n q f)))
  (fun p=>b e 4 7 (fun q=>b e 1 3 (fun r=>b e 4 6 (fun t=>w e s 1 3 6 4 7 rfl r h t q l)
  (fun t=>b e 2 6 (fun u=>b e 2 4 (fun v=>w e s 1 3 6 2 4 rfl r h u v m)
  (fun v=>b e 3 8 (fun x=>b e 5 8 (fun y=>w e s 0 5 8 3 6 rfl d y x h c)
  (fun y=>b e 4 8 (fun A=>w e s 1 3 8 4 7 rfl r x A q l)
  (fun A=>w e s 0 3 5 8 4 rfl a i y A f)))
  (fun x=>b e 2 8 (fun y=>b e 6 8 (fun A=>w e s 0 5 2 8 6 rfl d o y A c)
  (fun A=>w e s 0 3 8 6 4 rfl a x A t f))
  (fun y=>w e s 0 3 8 2 4 rfl a x y v f))))
  (fun u=>w e s 0 4 6 2 7 rfl f t u n g)))
  (fun r=>w e s 0 3 1 5 7 rfl a r j p g))
  (fun q=>w e s 0 3 5 7 4 rfl a i p q f)))
  (fun o=>w e s 0 3 5 2 7 rfl a i o n g)))
  (fun m=>w e s 0 3 5 1 4 rfl a i j m f))
  (fun l=>w e s 0 3 5 1 7 rfl a i j l g))))
  (fun h=>b e 4 6 (fun i=>b e 4 8 (fun j=>b e 5 8 (fun l=>w e s 0 5 8 4 6 rfl d l j i c)
  (fun l=>b e 2 8 (fun m=>w e s 0 2 8 4 6 rfl z m j i c)
  (fun m=>b e 2 7 (fun n=>b e 4 7 (fun o=>w e s 0 2 7 4 6 rfl z n o i c)
  (fun o=>b e 2 4 (fun p=>b e 2 5 (fun q=>w e s 0 5 2 4 6 rfl d q p i c)
  (fun q=>b e 6 8 (fun r=>w e s 0 2 4 8 6 rfl z p j r c)
  (fun r=>b e 3 5 (fun t=>b e 3 7 (fun u=>w e s 0 2 7 3 5 rfl z n u t d)
  (fun u=>b e 5 7 (fun v=>b e 2 6 (fun x=>w e s 0 5 7 2 6 rfl d v n x c)
  (fun x=>b e 1 6 (fun y=>b e 1 7 (fun A=>w e s 0 2 7 1 6 rfl z n A y c)
  (fun A=>b e 1 3 (fun B=>w e s 0 5 3 1 6 rfl d t B y c)
  (fun B=>w e s 0 3 1 7 4 rfl a B A o f)))
  (fun y=>b e 1 8 (fun A=>b e 1 7 (fun B=>w e s 1 7 2 4 8 rfl B n p j A)
  (fun B=>w e s 0 3 6 1 7 rfl a h y B g))
  (fun A=>w e s 1 6 2 5 8 rfl y x q l A))))
  (fun v=>w e s 3 6 8 5 7 rfl h r l v u)))
  (fun t=>w e s 2 5 3 6 8 rfl q t h r m))))
  (fun p=>b e 5 7 (fun q=>b e 2 6 (fun r=>w e s 0 5 7 2 6 rfl d q n r c)
  (fun r=>w e s 0 3 6 2 4 rfl a h r p f))
  (fun q=>w e s 2 4 7 5 8 rfl p o q l m))))
  (fun n=>b e 3 8 (fun o=>b e 2 6 (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>w e s 0 5 1 4 6 rfl d q r i c)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 5 rfl z p t q d)
  (fun t=>w e s 0 3 6 1 4 rfl a h t r f)))
  (fun q=>b e 1 7 (fun r=>b e 5 7 (fun t=>b e 1 6 (fun u=>w e s 0 5 7 1 6 rfl d t r u c)
  (fun u=>b e 1 4 (fun v=>b e 3 7 (fun x=>w e s 1 4 8 3 7 rfl v j o x r)
  (fun x=>b e 6 8 (fun y=>b e 3 5 (fun A=>w e s 0 5 3 8 6 rfl d A o y c)
  (fun A=>w e s 2 7 3 5 8 rfl n x A l m))
  (fun y=>w e s 2 7 3 6 8 rfl n x h y m)))
  (fun v=>w e s 0 3 6 1 4 rfl a h u v f)))
  (fun t=>b e 1 4 (fun u=>b e 3 7 (fun v=>w e s 1 4 8 3 7 rfl u j o v r)
  (fun v=>b e 6 8 (fun x=>b e 3 5 (fun y=>w e s 0 5 3 8 6 rfl d y o x c)
  (fun y=>w e s 2 7 3 5 8 rfl n v y l m))
  (fun x=>w e s 2 7 3 6 8 rfl n v h x m)))
  (fun u=>w e s 0 4 1 5 7 rfl f u q t g)))
  (fun r=>w e s 1 5 8 2 7 rfl q l m n r)))
  (fun p=>w e s 0 3 6 2 7 rfl a h p n g))
  (fun o=>w e s 0 3 8 2 7 rfl a o m n g)))))
  (fun j=>b e 6 8 (fun l=>b e 1 4 (fun m=>b e 1 5 (fun n=>w e s 0 5 1 4 6 rfl d n m i c)
  (fun n=>b e 2 7 (fun o=>b e 4 7 (fun p=>w e s 0 2 7 4 6 rfl z o p i c)
  (fun p=>b e 3 8 (fun q=>b e 1 3 (fun r=>w e s 1 3 8 6 4 rfl r q l i m)
  (fun r=>b e 3 5 (fun t=>w e s 0 5 3 8 6 rfl d t q l c)
  (fun t=>b e 5 8 (fun u=>b e 2 6 (fun v=>w e s 0 2 6 8 5 rfl z v l u d)
  (fun v=>b e 2 5 (fun x=>w e s 0 2 5 8 6 rfl z x u l c)
  (fun x=>w e s 1 3 6 2 5 rfl r h v x n)))
  (fun u=>w e s 0 3 5 8 4 rfl a t u j f))))
  (fun q=>w e s 0 3 8 4 7 rfl a q j p g)))
  (fun o=>b e 2 8 (fun p=>b e 2 5 (fun q=>w e s 0 5 2 8 6 rfl d q p l c)
  (fun q=>b e 2 6 (fun r=>b e 1 8 (fun t=>w e s 1 4 6 2 8 rfl m i r p t)
  (fun t=>b e 2 4 (fun u=>b e 1 6 (fun v=>w e s 0 2 4 1 6 rfl z u m v c)
  (fun v=>b e 5 8 (fun x=>w e s 0 2 6 8 5 rfl z r l x d)
  (fun x=>b e 3 5 (fun y=>b e 3 8 (fun A=>w e s 0 2 8 3 5 rfl z p A y d)
  (fun A=>w e s 1 5 8 3 6 rfl n x A h v))
  (fun y=>w e s 0 3 5 2 7 rfl a y q o g))))
  (fun u=>w e s 1 5 2 4 8 rfl n q u j t)))
  (fun r=>w e s 0 3 6 2 7 rfl a h r o g)))
  (fun p=>w e s 0 4 8 2 7 rfl f j p o g))))
  (fun m=>b e 1 6 (fun n=>b e 2 7 (fun o=>b e 4 7 (fun p=>w e s 0 2 7 4 6 rfl z o p i c)
  (fun p=>b e 3 8 (fun q=>b e 3 5 (fun r=>w e s 0 5 3 8 6 rfl d r q l c)
  (fun r=>b e 5 8 (fun t=>b e 1 8 (fun u=>w e s 0 5 8 1 6 rfl d t u n c)
  (fun u=>b e 1 7 (fun v=>w e s 0 2 7 1 6 rfl z o v n c)
  (fun v=>w e s 0 4 8 1 7 rfl f j u v g)))
  (fun t=>w e s 0 3 5 8 4 rfl a r t j f)))
  (fun q=>w e s 0 3 8 4 7 rfl a q j p g)))
  (fun o=>b e 2 8 (fun p=>b e 2 5 (fun q=>w e s 0 5 2 8 6 rfl d q p l c)
  (fun q=>b e 2 6 (fun r=>b e 5 8 (fun t=>w e s 0 2 6 8 5 rfl z r l t d)
  (fun t=>b e 4 7 (fun u=>b e 5 7 (fun v=>w e s 0 5 7 4 6 rfl d v u i c)
  (fun v=>w e s 0 4 8 5 7 rfl f j t v g))
  (fun u=>w e s 2 5 8 4 7 rfl q t j u o)))
  (fun r=>w e s 0 3 6 2 7 rfl a h r o g)))
  (fun p=>w e s 0 4 8 2 7 rfl f j p o g)))
  (fun n=>w e s 0 3 6 1 4 rfl a h n m f)))
  (fun l=>w e s 0 3 6 8 4 rfl a h l j f)))
  (fun i=>b e 3 7 (fun j=>b e 4 7 (fun l=>b e 1 6 (fun m=>b e 2 6 (fun n=>b e 1 5 (fun o=>w e s 0 2 6 1 5 rfl z n m o d)
  (fun o=>b e 3 5 (fun p=>b e 1 3 (fun q=>w e s 0 5 3 1 6 rfl d p q m c)
  (fun q=>b e 5 7 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 3 5 rfl z t j p d)
  (fun t=>b e 1 7 (fun u=>w e s 0 5 7 1 6 rfl d r u m c)
  (fun u=>b e 2 4 (fun v=>w e s 0 2 4 7 5 rfl z v l r d)
  (fun v=>b e 2 8 (fun x=>b e 3 8 (fun y=>w e s 0 2 8 3 5 rfl z x y p d)
  (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 6 rfl z x A m c)
  (fun A=>w e s 0 3 8 1 7 rfl a y A u g)))
  (fun x=>b e 3 8 (fun y=>b e 4 8 (fun A=>w e s 3 5 7 4 8 rfl p r l A y)
  (fun A=>w e s 0 4 8 2 7 rfl f A x t g))
  (fun y=>w e s 0 3 8 2 4 rfl a y x v f))))))
  (fun r=>w e s 0 3 1 5 7 rfl a q o r g)))
  (fun p=>b e 1 4 (fun q=>b e 1 7 (fun r=>b e 2 4 (fun t=>w e s 0 2 4 1 6 rfl z t q m c)
  (fun t=>b e 2 8 (fun u=>b e 4 8 (fun v=>w e s 1 4 8 2 6 rfl q v u n m)
  (fun v=>b e 5 8 (fun x=>w e s 0 5 8 2 6 rfl d x u n c)
  (fun x=>w e s 0 3 5 8 4 rfl a p x v f)))
  (fun u=>b e 3 8 (fun v=>b e 6 8 (fun x=>w e s 1 6 8 3 7 rfl m x v j r)
  (fun x=>b e 1 8 (fun y=>w e s 1 4 7 3 8 rfl q l j v y)
  (fun y=>w e s 1 5 3 6 8 rfl o p h x y)))
  (fun v=>w e s 0 3 8 2 4 rfl a v u t f))))
  (fun r=>w e s 0 3 5 1 7 rfl a p o r g))
  (fun q=>w e s 0 3 5 1 4 rfl a p o q f))))
  (fun n=>b e 2 7 (fun o=>b e 2 4 (fun p=>b e 3 5 (fun q=>w e s 0 2 7 3 5 rfl z o j q d)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 6 rfl z o r m c)
  (fun r=>b e 1 5 (fun t=>b e 1 4 (fun u=>w e s 0 2 4 1 5 rfl z p u t d)
  (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>w e s 0 5 8 1 6 rfl d x v m c)
  (fun x=>b e 2 8 (fun y=>w e s 0 2 8 1 5 rfl z y v t d)
  (fun y=>w e s 2 6 3 5 8 rfl n h q x y)))
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 2 4 8 3 7 rfl p y x j o)
  (fun y=>w e s 0 4 8 1 7 rfl f y v r g))
  (fun x=>w e s 0 3 8 1 4 rfl a x v u f))))
  (fun t=>w e s 0 3 5 1 7 rfl a q t r g))))
  (fun p=>w e s 0 3 6 2 4 rfl a h n p f))
  (fun o=>w e s 0 3 6 2 7 rfl a h n o g)))
  (fun m=>b e 1 7 (fun n=>b e 1 4 (fun o=>b e 1 3 (fun p=>b e 2 4 (fun q=>b e 2 7 (fun r=>w e s 1 3 7 2 4 rfl p j r q o)
  (fun r=>b e 2 6 (fun t=>b e 5 7 (fun u=>w e s 0 2 4 7 5 rfl z q l u d)
  (fun u=>b e 1 5 (fun v=>w e s 0 2 4 1 5 rfl z q o v d)
  (fun v=>b e 3 8 (fun x=>b e 2 8 (fun y=>w e s 1 3 8 2 4 rfl p x y q o)
  (fun y=>b e 1 8 (fun A=>w e s 1 4 7 3 8 rfl o l j x A)
  (fun A=>w e s 1 5 7 2 8 rfl v u r y A)))
  (fun x=>b e 5 8 (fun y=>b e 2 8 (fun A=>w e s 0 5 8 2 6 rfl d y A t c)
  (fun A=>w e s 0 3 8 2 7 rfl a x A r g))
  (fun y=>w e s 0 3 8 5 7 rfl a x y u g)))))
  (fun t=>w e s 0 3 6 2 7 rfl a h t r g)))
  (fun q=>b e 2 6 (fun r=>b e 3 8 (fun t=>b e 4 8 (fun u=>w e s 1 3 8 4 7 rfl p t u l n)
  (fun u=>b e 1 8 (fun v=>w e s 1 4 7 3 8 rfl o l j t v)
  (fun v=>b e 2 8 (fun x=>b e 5 8 (fun y=>w e s 0 5 8 2 6 rfl d y x r c)
  (fun y=>b e 3 5 (fun A=>w e s 0 2 8 3 5 rfl z x t A d)
  (fun A=>w e s 0 3 5 8 4 rfl a A y u f)))
  (fun x=>w e s 1 6 4 2 8 rfl m i q x v))))
  (fun t=>b e 2 8 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 2 6 rfl d v u r c)
  (fun v=>b e 1 5 (fun x=>b e 3 5 (fun y=>w e s 1 4 7 3 5 rfl o l j y x)
  (fun y=>b e 4 8 (fun A=>b e 2 5 (fun B=>w e s 1 4 8 2 5 rfl o A u B x)
  (fun B=>w e s 0 3 5 2 4 rfl a y B q f))
  (fun A=>w e s 0 3 5 8 4 rfl a y v A f)))
  (fun x=>w e s 1 5 8 3 6 rfl x v t h m)))
  (fun u=>w e s 0 3 8 2 4 rfl a t u q f)))
  (fun r=>w e s 0 3 6 2 4 rfl a h r q f)))
  (fun p=>w e s 0 3 1 6 4 rfl a p m i f))
  (fun o=>w e s 0 3 6 1 4 rfl a h m o f))
  (fun n=>w e s 0 3 6 1 7 rfl a h m n g)))
  (fun l=>w e s 0 3 6 4 7 rfl a h i l g))
  (fun j=>w e s 0 4 6 3 7 rfl f i h j g))))))
  (fun d=>b e 0 4 (fun f=>b e 0 7 (fun g=>b e 1 7 (fun h=>b e 1 6 (fun i=>b e 4 7 (fun j=>w e s 0 4 7 1 6 rfl f j h i c)
  (fun j=>b e 4 6 (fun l=>w e s 0 4 6 1 7 rfl f l i h g)
  (fun l=>b e 2 7 (fun m=>w e s 0 2 7 1 6 rfl z m h i c)
  (fun m=>b e 2 6 (fun n=>w e s 0 2 6 1 7 rfl z n i h g)
  (fun n=>b e 2 5 (fun o=>b e 1 5 (fun p=>w e s 0 2 5 1 6 rfl z o p i c)
  (fun p=>b e 1 8 (fun q=>b e 6 8 (fun r=>w e s 0 6 8 1 7 rfl c r q h g)
  (fun r=>b e 2 8 (fun t=>w e s 0 2 8 1 6 rfl z t q i c)
  (fun t=>w e s 2 7 4 6 8 rfl m j l r t)))
  (fun q=>b e 3 8 (fun r=>b e 3 6 (fun t=>b e 1 3 (fun u=>w e s 0 6 3 1 7 rfl c t u h g)
  (fun u=>b e 4 8 (fun v=>w e s 0 4 8 3 6 rfl f v r t c)
  (fun v=>b e 6 8 (fun x=>b e 3 7 (fun y=>w e s 0 6 8 3 7 rfl c x r y g)
  (fun y=>w e s 1 3 7 4 8 rfl u y j v q))
  (fun x=>w e s 2 6 8 4 7 rfl n x v j m))))
  (fun t=>b e 6 8 (fun u=>b e 3 7 (fun v=>w e s 0 6 8 3 7 rfl c u r v g)
  (fun v=>b e 2 4 (fun x=>b e 2 8 (fun y=>w e s 0 4 2 8 6 rfl f x y u c)
  (fun y=>b e 5 7 (fun A=>w e s 0 4 2 5 7 rfl f x o A g)
  (fun A=>w e s 1 5 7 2 8 rfl p A m y q)))
  (fun x=>w e s 2 4 6 3 7 rfl x l t v m)))
  (fun u=>b e 4 8 (fun v=>b e 3 5 (fun x=>b e 2 4 (fun y=>w e s 2 4 8 3 5 rfl y v r x o)
  (fun y=>b e 3 7 (fun A=>w e s 0 2 5 3 7 rfl z o x A g)
  (fun A=>w e s 2 4 6 3 7 rfl y l t A m)))
  (fun x=>w e s 1 5 3 6 8 rfl p x t u q))
  (fun v=>w e s 2 6 8 4 7 rfl n u v j m))))
  (fun r=>w e s 0 3 8 1 5 rfl a r q p d))))
  (fun o=>b e 5 7 (fun p=>b e 1 5 (fun q=>w e s 0 6 1 5 7 rfl c i q p g)
  (fun q=>b e 1 4 (fun r=>b e 3 7 (fun t=>b e 1 3 (fun u=>w e s 0 4 1 3 7 rfl f r u t g)
  (fun u=>b e 1 8 (fun v=>b e 6 8 (fun x=>w e s 0 4 1 8 6 rfl f r v x c)
  (fun x=>b e 2 8 (fun y=>w e s 0 2 8 1 4 rfl z y v r f)
  (fun y=>w e s 2 7 4 6 8 rfl m j l x y)))
  (fun v=>b e 6 8 (fun x=>b e 5 8 (fun y=>w e s 0 6 8 5 7 rfl c x y p g)
  (fun y=>w e s 0 3 1 8 5 rfl a u v y d))
  (fun x=>w e s 1 5 2 6 8 rfl q o n x v))))
  (fun t=>w e s 0 3 7 2 5 rfl a t m o d))
  (fun r=>w e s 1 4 6 2 5 rfl r l n o q)))
  (fun p=>w e s 2 5 7 4 6 rfl o p j l n)))))))
  (fun i=>b e 3 6 (fun j=>b e 1 3 (fun l=>w e s 0 6 3 1 7 rfl c j l h g)
  (fun l=>b e 2 8 (fun m=>b e 3 8 (fun n=>w e s 0 2 8 3 6 rfl z m n j c)
  (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 7 rfl z m o h g)
  (fun o=>b e 1 5 (fun p=>b e 5 8 (fun q=>b e 2 7 (fun r=>w e s 1 5 8 2 7 rfl p q m r h)
  (fun r=>b e 5 7 (fun t=>w e s 0 2 8 5 7 rfl z m q t g)
  (fun t=>b e 2 5 (fun u=>w e s 0 2 5 1 7 rfl z u p h g)
  (fun u=>b e 3 7 (fun v=>b e 4 7 (fun x=>w e s 0 4 7 3 6 rfl f x v j c)
  (fun x=>b e 4 6 (fun y=>w e s 0 4 6 3 7 rfl f y j v g)
  (fun y=>b e 2 6 (fun A=>w e s 0 2 6 3 7 rfl z A j v g)
  (fun A=>w e s 2 5 7 4 6 rfl u t x y A))))
  (fun v=>w e s 0 3 7 2 5 rfl a v r u d)))))
  (fun q=>w e s 0 3 1 8 5 rfl a l o q d))
  (fun p=>w e s 0 3 8 1 5 rfl a n o p d))))
  (fun m=>b e 2 5 (fun n=>b e 3 5 (fun o=>w e s 0 2 5 3 6 rfl z n o j c)
  (fun o=>b e 1 5 (fun p=>w e s 0 2 5 1 7 rfl z n p h g)
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 0 4 7 3 6 rfl f r q j c)
  (fun r=>b e 4 6 (fun t=>w e s 0 4 6 3 7 rfl f t j q g)
  (fun t=>b e 2 6 (fun u=>w e s 0 2 6 3 7 rfl z u j q g)
  (fun u=>b e 5 8 (fun v=>b e 6 8 (fun x=>w e s 0 2 5 8 6 rfl z n v x c)
  (fun x=>b e 2 7 (fun y=>w e s 0 2 7 3 6 rfl z y q j c)
  (fun y=>w e s 2 7 4 6 8 rfl y r t x m)))
  (fun v=>w e s 1 5 8 2 6 rfl p v m u i)))))
  (fun q=>b e 5 8 (fun r=>b e 6 8 (fun t=>w e s 0 2 5 8 6 rfl z n r t c)
  (fun t=>b e 3 8 (fun u=>b e 2 6 (fun v=>w e s 2 5 8 3 6 rfl n r u j v)
  (fun v=>b e 2 7 (fun x=>b e 1 8 (fun y=>w e s 1 7 2 5 8 rfl h x n r y)
  (fun y=>b e 4 8 (fun A=>w e s 0 2 5 8 4 rfl z n r A f)
  (fun A=>b e 2 4 (fun B=>b e 1 4 (fun C=>w e s 0 2 4 1 7 rfl z B C h g)
  (fun C=>w e s 1 4 8 2 6 rfl C A m v i))
  (fun B=>w e s 1 6 2 4 8 rfl i v B A y))))
  (fun x=>w e s 1 3 7 2 6 rfl l q x v i)))
  (fun u=>w e s 1 5 3 8 6 rfl p o u t i)))
  (fun r=>b e 6 8 (fun t=>b e 1 8 (fun u=>w e s 0 6 8 1 7 rfl c t u h g)
  (fun u=>w e s 0 3 1 8 5 rfl a l u r d))
  (fun t=>w e s 1 3 5 8 6 rfl l o r t i))))))
  (fun n=>b e 3 8 (fun o=>b e 4 8 (fun p=>w e s 0 4 8 3 6 rfl f p o j c)
  (fun p=>b e 3 7 (fun q=>b e 6 8 (fun r=>w e s 0 6 8 3 7 rfl c r o q g)
  (fun r=>b e 1 5 (fun t=>b e 5 8 (fun u=>w e s 1 5 8 3 7 rfl t u o q h)
  (fun u=>b e 3 5 (fun v=>b e 5 7 (fun x=>w e s 0 6 3 5 7 rfl c j v x g)
  (fun x=>b e 4 7 (fun y=>w e s 0 4 7 3 6 rfl f y q j c)
  (fun y=>w e s 2 5 7 4 8 rfl n x y p m)))
  (fun v=>w e s 1 3 5 8 6 rfl l v u r i)))
  (fun t=>w e s 1 5 2 8 6 rfl t n m r i)))
  (fun q=>b e 2 7 (fun r=>b e 1 4 (fun t=>w e s 0 2 7 1 4 rfl z r h t f)
  (fun t=>b e 2 6 (fun u=>b e 4 7 (fun v=>w e s 0 4 7 2 6 rfl f v r u c)
  (fun v=>b e 4 6 (fun x=>w e s 0 4 6 2 7 rfl f x u r g)
  (fun x=>w e s 1 3 7 4 6 rfl l q v x i)))
  (fun u=>w e s 1 4 8 2 6 rfl t p m u i)))
  (fun r=>w e s 0 3 7 2 5 rfl a q r n d))))
  (fun o=>w e s 0 3 8 2 5 rfl a o m n d)))))
  (fun j=>b e 1 5 (fun l=>b e 2 5 (fun m=>w e s 0 2 5 1 7 rfl z m l h g)
  (fun m=>b e 2 6 (fun n=>b e 2 8 (fun o=>b e 4 8 (fun p=>w e s 0 4 8 2 6 rfl f p o n c)
  (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 7 rfl z o q h g)
  (fun q=>b e 5 8 (fun r=>b e 2 7 (fun t=>w e s 1 5 8 2 7 rfl l r o t h)
  (fun t=>b e 3 7 (fun u=>b e 3 8 (fun v=>w e s 0 2 8 3 7 rfl z o v u g)
  (fun v=>b e 1 4 (fun x=>b e 4 6 (fun y=>w e s 0 6 4 1 7 rfl c y x h g)
  (fun y=>b e 1 3 (fun A=>w e s 0 4 1 3 7 rfl f x A u g)
  (fun A=>w e s 1 3 6 4 8 rfl A j y p q)))
  (fun x=>w e s 1 4 8 3 6 rfl x p v j i)))
  (fun u=>w e s 0 3 7 2 5 rfl a u t m d)))
  (fun r=>b e 6 8 (fun t=>b e 2 7 (fun u=>w e s 0 6 8 2 7 rfl c t o u g)
  (fun u=>b e 2 4 (fun v=>w e s 0 4 2 8 6 rfl f v o t c)
  (fun v=>b e 5 7 (fun x=>b e 1 4 (fun y=>w e s 0 4 1 5 7 rfl f y l x g)
  (fun y=>w e s 1 4 2 5 8 rfl y v m r q))
  (fun x=>w e s 2 4 8 5 7 rfl v p r x u))))
  (fun t=>w e s 0 3 6 8 5 rfl a j t r d)))))
  (fun o=>b e 3 8 (fun p=>b e 6 8 (fun q=>b e 3 7 (fun r=>w e s 0 6 8 3 7 rfl c q p r g)
  (fun r=>b e 2 7 (fun t=>b e 4 7 (fun u=>w e s 0 4 7 2 6 rfl f u t n c)
  (fun u=>b e 1 4 (fun v=>w e s 0 2 7 1 4 rfl z t h v f)
  (fun v=>w e s 1 4 7 3 6 rfl v u r j i)))
  (fun t=>w e s 0 3 7 2 5 rfl a r t m d)))
  (fun q=>b e 5 8 (fun r=>b e 3 7 (fun t=>w e s 1 5 8 3 7 rfl l r p t h)
  (fun t=>b e 2 7 (fun u=>b e 4 7 (fun v=>w e s 0 4 7 2 6 rfl f v u n c)
  (fun v=>b e 1 4 (fun x=>w e s 0 2 7 1 4 rfl z u h x f)
  (fun x=>w e s 1 4 7 3 6 rfl x v t j i)))
  (fun u=>w e s 0 3 7 2 5 rfl a t u m d)))
  (fun r=>w e s 0 3 6 8 5 rfl a j q r d)))
  (fun p=>w e s 0 3 8 2 5 rfl a p o m d)))
  (fun n=>w e s 0 3 6 2 5 rfl a j n m d)))
  (fun l=>w e s 0 3 6 1 5 rfl a j i l d))))
  (fun h=>b e 2 8 (fun i=>b e 4 8 (fun j=>b e 2 7 (fun l=>w e s 0 4 8 2 7 rfl f j i l g)
  (fun l=>b e 2 6 (fun m=>w e s 0 4 8 2 6 rfl f j i m c)
  (fun m=>b e 4 7 (fun n=>w e s 0 2 8 4 7 rfl z i j n g)
  (fun n=>b e 4 6 (fun o=>w e s 0 2 8 4 6 rfl z i j o c)
  (fun o=>b e 1 4 (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 4 rfl z i q p f)
  (fun q=>b e 2 5 (fun r=>b e 1 5 (fun t=>w e s 0 2 5 1 4 rfl z r t p f)
  (fun t=>b e 3 8 (fun u=>b e 3 7 (fun v=>w e s 0 2 8 3 7 rfl z i u v g)
  (fun v=>w e s 0 3 7 1 5 rfl a v h t d))
  (fun u=>w e s 0 3 8 1 5 rfl a u q t d)))
  (fun r=>b e 5 7 (fun t=>b e 5 8 (fun u=>w e s 0 2 8 5 7 rfl z i u t g)
  (fun u=>w e s 1 7 2 5 8 rfl h l r u q))
  (fun t=>w e s 2 5 7 4 6 rfl r t n o m))))
  (fun p=>w e s 1 4 6 2 7 rfl p o m l h))))))
  (fun j=>b e 3 7 (fun l=>b e 3 8 (fun m=>w e s 0 2 8 3 7 rfl z i m l g)
  (fun m=>b e 3 6 (fun n=>b e 4 7 (fun o=>w e s 0 4 7 3 6 rfl f o l n c)
  (fun o=>b e 1 3 (fun p=>b e 1 6 (fun q=>w e s 0 6 1 3 7 rfl c q p l g)
  (fun q=>b e 6 8 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 3 6 rfl z t l n c)
  (fun t=>b e 4 6 (fun u=>w e s 0 2 8 6 4 rfl z i r u f)
  (fun u=>b e 2 4 (fun v=>w e s 0 4 2 8 6 rfl f v i r c)
  (fun v=>w e s 1 6 4 2 7 rfl q u v t h))))
  (fun r=>w e s 1 6 8 4 7 rfl q r j o h)))
  (fun p=>w e s 1 3 8 4 7 rfl p m j o h)))
  (fun n=>b e 1 6 (fun o=>b e 1 3 (fun p=>w e s 0 6 1 3 7 rfl c o p l g)
  (fun p=>b e 4 7 (fun q=>b e 1 4 (fun r=>w e s 0 6 1 4 7 rfl c o r q g)
  (fun r=>b e 6 8 (fun t=>b e 2 7 (fun u=>w e s 0 6 8 2 7 rfl c t i u g)
  (fun u=>b e 2 4 (fun v=>w e s 0 4 2 8 6 rfl f v i t c)
  (fun v=>b e 1 8 (fun x=>w e s 0 2 8 1 6 rfl z i x o c)
  (fun x=>w e s 1 7 2 4 8 rfl h u v j x))))
  (fun t=>w e s 1 3 6 8 4 rfl p n t j r)))
  (fun q=>w e s 1 3 8 4 7 rfl p m j q h)))
  (fun o=>b e 1 4 (fun p=>b e 1 3 (fun q=>w e s 0 4 1 3 7 rfl f p q l g)
  (fun q=>b e 1 5 (fun r=>b e 5 7 (fun t=>w e s 0 4 1 5 7 rfl f p r t g)
  (fun t=>w e s 0 3 1 7 5 rfl a q h t d))
  (fun r=>w e s 0 3 6 1 5 rfl a n o r d)))
  (fun p=>w e s 1 4 8 3 6 rfl p j m n o)))))
  (fun l=>b e 1 5 (fun m=>b e 1 4 (fun n=>b e 5 7 (fun o=>w e s 0 4 1 5 7 rfl f n m o g)
  (fun o=>b e 1 3 (fun p=>b e 3 6 (fun q=>w e s 0 4 1 3 6 rfl f n p q c)
  (fun q=>b e 1 8 (fun r=>w e s 0 2 8 1 4 rfl z i r n f)
  (fun r=>b e 6 8 (fun t=>b e 2 7 (fun u=>w e s 0 6 8 2 7 rfl c t i u g)
  (fun u=>b e 2 4 (fun v=>w e s 0 4 2 8 6 rfl f v i t c)
  (fun v=>w e s 1 7 2 4 8 rfl h u v j r)))
  (fun t=>w e s 1 7 3 6 8 rfl h l q t r))))
  (fun p=>w e s 0 3 1 7 5 rfl a p h o d)))
  (fun n=>b e 3 8 (fun o=>b e 3 6 (fun p=>w e s 0 2 8 3 6 rfl z i o p c)
  (fun p=>b e 4 6 (fun q=>b e 6 8 (fun r=>w e s 0 2 8 6 4 rfl z i r q f)
  (fun r=>b e 4 7 (fun t=>b e 1 3 (fun u=>b e 2 5 (fun v=>w e s 1 3 8 2 5 rfl u o i v m)
  (fun v=>b e 2 7 (fun x=>w e s 0 2 7 4 6 rfl z x t q c)
  (fun x=>w e s 0 3 7 2 5 rfl a l x v d)))
  (fun u=>w e s 1 3 6 8 4 rfl u p r j n))
  (fun t=>w e s 3 6 8 4 7 rfl p r j t l)))
  (fun q=>w e s 1 4 6 3 7 rfl n q p l h)))
  (fun o=>w e s 1 4 8 3 7 rfl n j o l h)))
  (fun m=>w e s 0 3 7 1 5 rfl a l h m d))))
  (fun i=>b e 2 5 (fun j=>b e 3 7 (fun l=>b e 3 5 (fun m=>w e s 0 2 5 3 7 rfl z j m l g)
  (fun m=>b e 3 6 (fun n=>b e 4 7 (fun o=>w e s 0 4 7 3 6 rfl f o l n c)
  (fun o=>b e 4 6 (fun p=>w e s 0 4 6 3 7 rfl f p n l g)
  (fun p=>b e 2 7 (fun q=>w e s 0 2 7 3 6 rfl z q l n c)
  (fun q=>b e 6 8 (fun r=>b e 3 8 (fun t=>w e s 0 6 8 3 7 rfl c r t l g)
  (fun t=>b e 5 7 (fun u=>b e 5 8 (fun v=>w e s 0 2 5 8 6 rfl z j v r c)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 3 7 rfl z x n l g)
  (fun x=>b e 1 5 (fun y=>b e 1 6 (fun A=>w e s 0 2 5 1 6 rfl z j y A c)
  (fun A=>b e 2 4 (fun B=>w e s 0 4 2 5 7 rfl f B j u g)
  (fun B=>w e s 1 6 2 4 7 rfl A x B o h)))
  (fun y=>w e s 1 5 8 2 7 rfl y v i q h))))
  (fun u=>w e s 2 7 5 3 8 rfl q u m t i)))
  (fun r=>w e s 2 7 4 6 8 rfl q o p r i)))))
  (fun n=>b e 1 6 (fun o=>b e 1 3 (fun p=>w e s 0 6 1 3 7 rfl c o p l g)
  (fun p=>b e 5 7 (fun q=>b e 2 6 (fun r=>w e s 0 6 2 5 7 rfl c r j q g)
  (fun r=>b e 5 8 (fun t=>b e 2 7 (fun u=>b e 3 8 (fun v=>w e s 2 5 8 3 7 rfl j t v l u)
  (fun v=>b e 4 8 (fun x=>w e s 0 2 5 8 4 rfl z j t x f)
  (fun x=>b e 2 4 (fun y=>w e s 0 4 2 5 7 rfl f y j q g)
  (fun y=>w e s 2 4 8 3 6 rfl y x v n r))))
  (fun u=>w e s 1 3 6 2 7 rfl p n r u h))
  (fun t=>w e s 2 6 3 5 8 rfl r n m t i)))
  (fun q=>w e s 0 3 1 7 5 rfl a p h q d)))
  (fun o=>b e 5 7 (fun p=>b e 2 6 (fun q=>w e s 0 6 2 5 7 rfl c q j p g)
  (fun q=>b e 5 8 (fun r=>b e 6 8 (fun t=>w e s 0 2 5 8 6 rfl z j r t c)
  (fun t=>b e 2 7 (fun u=>b e 3 8 (fun v=>w e s 2 5 8 3 7 rfl j r v l u)
  (fun v=>b e 1 5 (fun x=>b e 1 3 (fun y=>w e s 1 3 7 2 5 rfl y l u j x)
  (fun y=>w e s 1 3 8 2 6 rfl y v i q o))
  (fun x=>w e s 0 3 6 1 5 rfl a n o x d)))
  (fun u=>w e s 1 6 8 2 7 rfl o t i u h)))
  (fun r=>w e s 2 6 3 5 8 rfl q n m r i)))
  (fun p=>w e s 1 6 3 5 7 rfl o n m p h)))))
  (fun l=>b e 1 5 (fun m=>b e 1 6 (fun n=>w e s 0 2 5 1 6 rfl z j m n c)
  (fun n=>b e 1 4 (fun o=>w e s 0 2 5 1 4 rfl z j m o f)
  (fun o=>b e 6 8 (fun p=>b e 5 8 (fun q=>w e s 0 2 5 8 6 rfl z j q p c)
  (fun q=>b e 4 8 (fun r=>b e 4 7 (fun t=>w e s 0 6 8 4 7 rfl c p r t g)
  (fun t=>b e 3 6 (fun u=>b e 3 8 (fun v=>w e s 0 4 8 3 6 rfl f r v u c)
  (fun v=>b e 2 4 (fun x=>w e s 0 2 4 8 6 rfl z x r p c)
  (fun x=>w e s 2 4 7 3 8 rfl x t l v i)))
  (fun u=>w e s 1 4 7 3 6 rfl o t l u n)))
  (fun r=>b e 5 7 (fun t=>b e 2 6 (fun u=>w e s 0 6 2 5 7 rfl c u j t g)
  (fun u=>w e s 1 4 8 2 6 rfl o r i u n))
  (fun t=>w e s 1 4 8 5 7 rfl o r q t h))))
  (fun p=>b e 3 8 (fun q=>b e 2 7 (fun r=>b e 2 4 (fun t=>b e 4 6 (fun u=>w e s 0 6 4 2 7 rfl c u t r g)
  (fun u=>b e 3 6 (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 6 rfl f x q v c)
  (fun x=>b e 4 7 (fun y=>b e 2 6 (fun A=>w e s 0 4 7 2 6 rfl f y r A c)
  (fun A=>w e s 1 4 8 2 6 rfl o x i A n))
  (fun y=>w e s 1 6 8 4 7 rfl n p x y h)))
  (fun v=>w e s 1 4 6 3 7 rfl o u v l h)))
  (fun t=>w e s 1 4 2 8 6 rfl o t i p n))
  (fun r=>w e s 1 6 8 2 7 rfl n p i r h))
  (fun q=>w e s 1 6 8 3 7 rfl n p q l h)))))
  (fun m=>w e s 0 3 7 1 5 rfl a l h m d)))
  (fun j=>b e 3 8 (fun l=>b e 3 6 (fun m=>b e 4 8 (fun n=>w e s 0 4 8 3 6 rfl f n l m c)
  (fun n=>b e 1 4 (fun o=>b e 1 3 (fun p=>w e s 0 4 1 3 6 rfl f o p m c)
  (fun p=>b e 5 7 (fun q=>b e 3 5 (fun r=>w e s 0 6 3 5 7 rfl c m r q g)
  (fun r=>b e 1 8 (fun t=>b e 6 8 (fun u=>w e s 0 4 1 8 6 rfl f o t u c)
  (fun u=>b e 1 5 (fun v=>w e s 0 4 1 5 7 rfl f o v q g)
  (fun v=>b e 1 6 (fun x=>b e 4 7 (fun y=>w e s 0 6 1 4 7 rfl c x o y g)
  (fun y=>b e 2 4 (fun A=>w e s 0 2 4 1 6 rfl z A o x c)
  (fun A=>w e s 1 5 2 4 7 rfl v j A y h)))
  (fun x=>w e s 1 5 2 8 6 rfl v j i u x))))
  (fun t=>w e s 1 3 5 2 8 rfl p r j i t)))
  (fun q=>w e s 0 3 1 7 5 rfl a p h q d)))
  (fun o=>b e 2 7 (fun p=>b e 1 5 (fun q=>b e 3 7 (fun r=>w e s 0 2 7 3 6 rfl z p r m c)
  (fun r=>b e 5 7 (fun t=>b e 3 5 (fun u=>w e s 0 6 3 5 7 rfl c m u t g)
  (fun u=>b e 1 6 (fun v=>w e s 0 6 1 5 7 rfl c v q t g)
  (fun v=>b e 2 6 (fun x=>b e 4 7 (fun y=>w e s 0 4 7 2 6 rfl f y p x c)
  (fun y=>b e 5 8 (fun A=>b e 6 8 (fun B=>w e s 0 6 8 5 7 rfl c B A t g)
  (fun B=>w e s 1 6 8 4 7 rfl v B n y h))
  (fun A=>w e s 3 5 8 4 7 rfl u A n y r)))
  (fun x=>w e s 1 4 8 2 6 rfl o n i x v))))
  (fun t=>b e 4 7 (fun u=>b e 5 8 (fun v=>b e 1 6 (fun x=>w e s 1 5 8 3 6 rfl q v l m x)
  (fun x=>b e 2 6 (fun y=>w e s 0 4 7 2 6 rfl f u p y c)
  (fun y=>w e s 1 4 8 2 6 rfl o n i y x)))
  (fun v=>w e s 1 4 8 5 7 rfl o n v t h))
  (fun u=>w e s 2 5 7 4 8 rfl j t u n i))))
  (fun q=>w e s 1 4 8 2 5 rfl o n i j q))
  (fun p=>w e s 1 4 8 2 7 rfl o n i p h))))
  (fun m=>b e 2 6 (fun n=>b e 6 8 (fun o=>b e 3 7 (fun p=>w e s 0 6 8 3 7 rfl c o l p g)
  (fun p=>b e 2 7 (fun q=>b e 4 6 (fun r=>w e s 0 4 6 2 7 rfl f r n q g)
  (fun r=>b e 1 4 (fun t=>b e 1 8 (fun u=>w e s 0 4 1 8 6 rfl f t u o c)
  (fun u=>b e 5 7 (fun v=>b e 1 5 (fun x=>w e s 0 4 1 5 7 rfl f t x v g)
  (fun x=>w e s 0 3 7 1 5 rfl a p h x d))
  (fun v=>w e s 1 7 5 2 8 rfl h v j i u)))
  (fun t=>w e s 1 4 6 3 7 rfl t r m p h)))
  (fun q=>w e s 0 3 7 2 5 rfl a p q j d)))
  (fun o=>b e 3 5 (fun p=>b e 5 8 (fun q=>b e 4 7 (fun r=>b e 2 7 (fun t=>w e s 0 4 7 2 6 rfl f r t n c)
  (fun t=>b e 3 7 (fun u=>b e 4 8 (fun v=>w e s 0 4 8 3 7 rfl f v l u g)
  (fun v=>b e 1 6 (fun x=>b e 1 4 (fun y=>w e s 0 2 6 1 4 rfl z n x y f)
  (fun y=>w e s 1 4 8 2 7 rfl y v i t h))
  (fun x=>w e s 1 6 8 2 7 rfl x o i t h)))
  (fun u=>w e s 0 3 7 2 5 rfl a u t j d)))
  (fun r=>b e 1 6 (fun t=>b e 1 4 (fun u=>w e s 0 2 6 1 4 rfl z n t u f)
  (fun u=>b e 4 8 (fun v=>b e 5 7 (fun x=>w e s 0 4 8 5 7 rfl f v q x g)
  (fun x=>b e 1 8 (fun y=>w e s 0 4 8 1 6 rfl f v y t c)
  (fun y=>w e s 1 7 5 2 8 rfl h x j i y)))
  (fun v=>b e 5 7 (fun x=>b e 1 5 (fun y=>w e s 0 6 1 5 7 rfl c t y x g)
  (fun y=>w e s 1 4 8 2 5 rfl u v i j y))
  (fun x=>w e s 2 5 7 4 8 rfl j x r v i))))
  (fun t=>b e 4 8 (fun u=>b e 1 5 (fun v=>b e 1 4 (fun x=>w e s 1 4 8 3 5 rfl x u l p v)
  (fun x=>b e 3 7 (fun y=>w e s 0 4 8 3 7 rfl f u l y g)
  (fun y=>w e s 1 4 7 3 6 rfl x r y m t)))
  (fun v=>w e s 0 3 6 1 5 rfl a m t v d))
  (fun u=>w e s 1 6 8 4 7 rfl t o u r h))))
  (fun q=>w e s 0 3 6 8 5 rfl a m o q d))
  (fun p=>w e s 2 5 3 6 8 rfl j p m o i)))
  (fun n=>w e s 0 3 6 2 5 rfl a m n j d)))
  (fun l=>w e s 0 3 8 2 5 rfl a l i j d)))))
  (fun g=>b e 3 6 (fun h=>b e 2 5 (fun i=>b e 3 5 (fun j=>w e s 0 2 5 3 6 rfl z i j h c)
  (fun j=>b e 1 5 (fun l=>b e 1 6 (fun m=>w e s 0 2 5 1 6 rfl z i l m c)
  (fun m=>b e 1 4 (fun n=>w e s 0 2 5 1 4 rfl z i l n f)
  (fun n=>b e 4 7 (fun o=>b e 3 7 (fun p=>w e s 0 4 7 3 6 rfl f o p h c)
  (fun p=>b e 5 7 (fun q=>w e s 0 2 5 7 4 rfl z i q o f)
  (fun q=>b e 5 8 (fun r=>b e 6 8 (fun t=>w e s 0 2 5 8 6 rfl z i r t c)
  (fun t=>b e 4 8 (fun u=>w e s 0 2 5 8 4 rfl z i r u f)
  (fun u=>b e 1 7 (fun v=>b e 2 4 (fun x=>w e s 1 5 2 4 7 rfl l i x o v)
  (fun x=>b e 2 8 (fun y=>b e 2 7 (fun A=>w e s 1 5 8 2 7 rfl l r y A v)
  (fun A=>b e 3 8 (fun B=>w e s 0 2 8 3 6 rfl z y B h c)
  (fun B=>w e s 2 4 8 3 7 rfl x u B p A)))
  (fun y=>w e s 1 4 2 8 6 rfl n x y t m)))
  (fun v=>b e 3 8 (fun x=>b e 2 6 (fun y=>w e s 2 5 8 3 6 rfl i r x h y)
  (fun y=>b e 2 8 (fun A=>w e s 0 2 8 3 6 rfl z A x h c)
  (fun A=>w e s 1 4 8 2 6 rfl n u A y m)))
  (fun x=>w e s 1 4 8 3 7 rfl n u x p v)))))
  (fun r=>b e 3 8 (fun t=>b e 4 8 (fun u=>w e s 0 4 8 3 6 rfl f u t h c)
  (fun u=>b e 1 7 (fun v=>b e 2 4 (fun x=>w e s 1 5 2 4 7 rfl l i x o v)
  (fun x=>b e 2 7 (fun y=>b e 2 8 (fun A=>w e s 0 2 8 3 6 rfl z A t h c)
  (fun A=>b e 2 6 (fun B=>w e s 0 4 7 2 6 rfl f o y B c)
  (fun B=>w e s 1 4 8 2 6 rfl n u A B m)))
  (fun y=>w e s 2 4 8 5 7 rfl x u r q y)))
  (fun v=>w e s 1 4 8 5 7 rfl n u r q v)))
  (fun t=>w e s 0 3 8 5 7 rfl a t r q g)))))
  (fun o=>b e 1 3 (fun p=>b e 2 6 (fun q=>w e s 1 3 6 2 5 rfl p h q i l)
  (fun q=>b e 2 7 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 6 rfl z r t h c)
  (fun t=>b e 3 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 6 rfl z v u h c)
  (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 6 rfl f x u h c)
  (fun x=>w e s 1 4 8 2 6 rfl n x v q m)))
  (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>b e 1 7 (fun y=>w e s 1 7 2 5 8 rfl y r i x v)
  (fun y=>b e 6 8 (fun A=>w e s 0 2 5 8 6 rfl z i x A c)
  (fun A=>w e s 1 6 8 3 7 rfl m A u t y)))
  (fun x=>w e s 0 5 8 3 7 rfl d x u t g))
  (fun v=>w e s 1 4 7 3 8 rfl n o t u v))))
  (fun r=>w e s 1 4 7 2 6 rfl n o r q m)))
  (fun p=>w e s 0 3 1 4 7 rfl a p n o g)))))
  (fun l=>b e 1 7 (fun m=>b e 4 7 (fun n=>b e 3 7 (fun o=>w e s 0 4 7 3 6 rfl f n o h c)
  (fun o=>b e 1 3 (fun p=>b e 4 6 (fun q=>w e s 1 3 6 4 7 rfl p h q n m)
  (fun q=>b e 1 6 (fun r=>w e s 0 4 7 1 6 rfl f n m r c)
  (fun r=>b e 1 4 (fun t=>w e s 0 4 1 3 6 rfl f t p h c)
  (fun t=>b e 5 7 (fun u=>w e s 0 2 5 7 4 rfl z i u n f)
  (fun u=>b e 3 8 (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 6 rfl f x v h c)
  (fun x=>b e 5 8 (fun y=>b e 2 6 (fun A=>w e s 2 5 8 3 6 rfl i y v h A)
  (fun A=>b e 2 7 (fun B=>b e 1 8 (fun C=>w e s 1 7 2 5 8 rfl m B i y C)
  (fun C=>b e 2 8 (fun D=>w e s 0 2 8 3 6 rfl z D v h c)
  (fun D=>w e s 1 4 6 2 8 rfl t q A D C)))
  (fun B=>w e s 1 5 7 2 6 rfl l u B A r)))
  (fun y=>w e s 1 5 8 4 6 rfl l y x q r)))
  (fun v=>b e 4 8 (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 4 rfl z i y x f)
  (fun y=>w e s 0 3 8 5 7 rfl a v y u g))
  (fun x=>w e s 1 4 8 3 5 rfl t x v j l)))))))
  (fun p=>w e s 0 5 1 3 7 rfl d l p o g)))
  (fun n=>b e 1 4 (fun o=>b e 1 3 (fun p=>w e s 0 4 1 3 6 rfl f o p h c)
  (fun p=>b e 3 7 (fun q=>b e 4 6 (fun r=>w e s 1 4 6 3 7 rfl o r h q m)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 1 4 rfl z t m o f)
  (fun t=>b e 3 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 6 rfl z v u h c)
  (fun v=>b e 6 8 (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 6 rfl z i y x c)
  (fun y=>w e s 0 5 8 2 7 rfl d y v t g))
  (fun x=>w e s 2 7 4 6 8 rfl t n r x v)))
  (fun u=>b e 4 8 (fun v=>b e 5 8 (fun x=>w e s 0 2 5 8 4 rfl z i x v f)
  (fun x=>b e 2 8 (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 4 rfl z y A o f)
  (fun A=>w e s 0 3 1 8 5 rfl a p A x d))
  (fun y=>w e s 0 3 8 2 7 rfl a u y t g)))
  (fun v=>w e s 0 3 8 4 7 rfl a u v n g)))))
  (fun q=>w e s 0 5 1 3 7 rfl d l p q g)))
  (fun o=>w e s 0 5 1 4 7 rfl d l o n g)))
  (fun m=>w e s 0 3 5 1 7 rfl a j l m g))))
  (fun i=>b e 2 7 (fun j=>b e 3 7 (fun l=>w e s 0 2 7 3 6 rfl z j l h c)
  (fun l=>b e 1 7 (fun m=>b e 1 6 (fun n=>w e s 0 2 7 1 6 rfl z j m n c)
  (fun n=>b e 1 4 (fun o=>w e s 0 2 7 1 4 rfl z j m o f)
  (fun o=>b e 4 7 (fun p=>b e 2 6 (fun q=>w e s 0 4 7 2 6 rfl f p j q c)
  (fun q=>b e 4 6 (fun r=>w e s 0 2 7 4 6 rfl z j p r c)
  (fun r=>b e 1 5 (fun t=>b e 2 8 (fun u=>b e 5 8 (fun v=>w e s 1 5 8 2 7 rfl t v u j m)
  (fun v=>b e 1 8 (fun x=>b e 5 7 (fun y=>w e s 1 5 7 2 8 rfl t y j u x)
  (fun y=>b e 3 8 (fun A=>w e s 0 2 8 3 6 rfl z u A h c)
  (fun A=>w e s 0 3 8 5 7 rfl a A v y g)))
  (fun x=>w e s 1 6 2 5 8 rfl n q i v x)))
  (fun u=>b e 4 8 (fun v=>b e 3 8 (fun x=>w e s 0 4 8 3 6 rfl f v x h c)
  (fun x=>w e s 0 3 8 2 5 rfl a x u i d))
  (fun v=>w e s 1 4 8 2 6 rfl o v u q n)))
  (fun t=>w e s 1 4 6 2 5 rfl o r q i t))))
  (fun p=>b e 2 4 (fun q=>b e 1 3 (fun r=>b e 2 6 (fun t=>w e s 1 3 6 2 7 rfl r h t j m)
  (fun t=>b e 3 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 6 rfl z v u h c)
  (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 6 rfl f x u h c)
  (fun x=>w e s 1 4 8 2 6 rfl o x v t n)))
  (fun u=>b e 1 8 (fun v=>b e 4 8 (fun x=>w e s 1 7 2 4 8 rfl m j q x v)
  (fun x=>w e s 0 3 8 4 7 rfl a u x p g))
  (fun v=>w e s 1 4 7 3 8 rfl o p l u v))))
  (fun r=>w e s 0 3 1 4 7 rfl a r o p g))
  (fun q=>w e s 0 5 2 4 7 rfl d i q p g)))))
  (fun m=>b e 1 5 (fun n=>b e 3 8 (fun o=>b e 4 8 (fun p=>w e s 0 4 8 3 6 rfl f p o h c)
  (fun p=>b e 2 8 (fun q=>w e s 0 2 8 3 6 rfl z q o h c)
  (fun q=>b e 4 7 (fun r=>b e 2 6 (fun t=>w e s 0 4 7 2 6 rfl f r j t c)
  (fun t=>b e 4 6 (fun u=>w e s 0 2 7 4 6 rfl z j r u c)
  (fun u=>b e 5 8 (fun v=>b e 1 6 (fun x=>w e s 1 5 8 3 6 rfl n v o h x)
  (fun x=>b e 5 7 (fun y=>b e 1 4 (fun A=>b e 1 8 (fun B=>w e s 1 4 7 5 8 rfl A r y v B)
  (fun B=>b e 2 4 (fun C=>w e s 1 4 2 7 5 rfl A C j y n)
  (fun C=>w e s 1 6 2 4 8 rfl x t C p B)))
  (fun A=>w e s 1 4 8 2 6 rfl A p q t x))
  (fun y=>w e s 1 6 2 5 7 rfl x t i y m)))
  (fun v=>w e s 2 5 8 4 6 rfl i v p u t))))
  (fun r=>b e 5 7 (fun t=>b e 5 8 (fun u=>b e 1 6 (fun v=>w e s 1 5 8 3 6 rfl n u o h v)
  (fun v=>b e 6 8 (fun x=>b e 2 6 (fun y=>w e s 2 6 8 5 7 rfl y x u t j)
  (fun y=>b e 2 4 (fun A=>b e 1 4 (fun B=>w e s 1 4 2 7 5 rfl B A j t n)
  (fun B=>w e s 1 4 8 2 6 rfl B p q y v))
  (fun A=>w e s 0 5 2 4 7 rfl d i A r g)))
  (fun x=>w e s 1 6 8 4 7 rfl v x p r m)))
  (fun u=>w e s 0 5 8 4 7 rfl d u p r g))
  (fun t=>w e s 2 5 7 4 8 rfl i t r p q)))))
  (fun o=>b e 5 8 (fun p=>b e 2 8 (fun q=>b e 1 8 (fun r=>b e 5 7 (fun t=>w e s 1 5 7 2 8 rfl n t j q r)
  (fun t=>b e 1 3 (fun u=>b e 6 8 (fun v=>w e s 1 3 6 8 5 rfl u h v p n)
  (fun v=>b e 1 6 (fun x=>w e s 0 2 8 1 6 rfl z q r x c)
  (fun x=>w e s 1 6 8 3 7 rfl x v o l m)))
  (fun u=>w e s 0 3 1 7 5 rfl a u m t d)))
  (fun r=>w e s 0 3 8 1 7 rfl a o r m g))
  (fun q=>w e s 0 3 8 2 5 rfl a o q i d))
  (fun p=>w e s 0 5 8 3 7 rfl d p o l g)))
  (fun n=>w e s 0 3 7 1 5 rfl a l m n d))))
  (fun j=>b e 3 7 (fun l=>b e 4 7 (fun m=>w e s 0 4 7 3 6 rfl f m l h c)
  (fun m=>b e 2 4 (fun n=>b e 3 5 (fun o=>b e 2 8 (fun p=>b e 3 8 (fun q=>w e s 0 2 8 3 6 rfl z p q h c)
  (fun q=>b e 4 8 (fun r=>b e 2 6 (fun t=>w e s 0 4 8 2 6 rfl f r p t c)
  (fun t=>b e 4 6 (fun u=>w e s 0 2 8 4 6 rfl z p r u c)
  (fun u=>b e 5 7 (fun v=>b e 1 4 (fun x=>b e 1 3 (fun y=>w e s 0 4 1 3 6 rfl f x y h c)
  (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 4 rfl z p A x f)
  (fun A=>b e 1 7 (fun B=>b e 5 8 (fun C=>w e s 1 4 8 5 7 rfl x r C v B)
  (fun C=>w e s 0 3 1 8 5 rfl a y A C d))
  (fun B=>w e s 0 3 8 1 7 rfl a q A B g))))
  (fun x=>b e 1 6 (fun y=>b e 1 7 (fun A=>w e s 1 6 3 5 7 rfl y h o v A)
  (fun A=>w e s 1 4 6 2 7 rfl x u t j A))
  (fun y=>w e s 1 4 7 2 6 rfl x m j t y)))
  (fun v=>w e s 2 5 7 4 6 rfl i v m u t))))
  (fun r=>w e s 0 3 8 4 7 rfl a q r m g)))
  (fun p=>b e 5 8 (fun q=>b e 3 8 (fun r=>b e 4 8 (fun t=>w e s 0 4 8 3 6 rfl f t r h c)
  (fun t=>b e 5 7 (fun u=>b e 6 8 (fun v=>w e s 3 6 8 5 7 rfl h v q u l)
  (fun v=>b e 4 6 (fun x=>b e 1 4 (fun y=>b e 1 7 (fun A=>w e s 1 4 6 3 7 rfl y x h l A)
  (fun A=>b e 1 6 (fun B=>w e s 0 2 4 1 6 rfl z n y B c)
  (fun B=>w e s 1 6 8 2 7 rfl B v p j A)))
  (fun y=>b e 1 7 (fun A=>b e 1 8 (fun B=>w e s 1 7 3 5 8 rfl A l o q B)
  (fun B=>w e s 1 4 7 2 8 rfl y m j p B))
  (fun A=>w e s 1 4 8 2 7 rfl y t p j A)))
  (fun x=>w e s 2 7 4 6 8 rfl j m x v p)))
  (fun u=>w e s 2 5 7 4 8 rfl i u m t p)))
  (fun r=>w e s 0 3 8 2 5 rfl a r p i d))
  (fun q=>w e s 0 5 8 2 7 rfl d q p j g)))
  (fun o=>w e s 0 3 5 2 7 rfl a o i j g))
  (fun n=>w e s 0 5 2 4 7 rfl d i n m g)))
  (fun l=>w e s 0 3 7 2 5 rfl a l j i d))))
  (fun h=>b e 2 5 (fun i=>b e 5 8 (fun j=>b e 6 8 (fun l=>w e s 0 2 5 8 6 rfl z i j l c)
  (fun l=>b e 4 8 (fun m=>w e s 0 2 5 8 4 rfl z i j m f)
  (fun m=>b e 4 7 (fun n=>b e 2 7 (fun o=>b e 2 6 (fun p=>w e s 0 4 7 2 6 rfl f n o p c)
  (fun p=>b e 4 6 (fun q=>w e s 0 2 7 4 6 rfl z o n q c)
  (fun q=>b e 1 7 (fun r=>b e 1 8 (fun t=>w e s 1 7 2 5 8 rfl r o i j t)
  (fun t=>b e 1 3 (fun u=>b e 3 5 (fun v=>w e s 1 3 5 2 7 rfl u v i o r)
  (fun v=>b e 1 5 (fun x=>b e 2 4 (fun y=>w e s 1 5 2 4 7 rfl x i y n r)
  (fun y=>b e 1 6 (fun A=>w e s 0 2 5 1 6 rfl z i x A c)
  (fun A=>w e s 1 6 2 4 8 rfl A p y m t)))
  (fun x=>w e s 1 5 3 6 8 rfl x v h l t)))
  (fun u=>w e s 1 3 6 4 8 rfl u h q m t)))
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 0 2 5 1 6 rfl z i u t c)
  (fun u=>b e 3 7 (fun v=>b e 3 8 (fun x=>w e s 2 5 8 3 7 rfl i j x v o)
  (fun x=>b e 2 4 (fun y=>b e 3 5 (fun A=>w e s 2 4 7 3 5 rfl y n v A i)
  (fun A=>w e s 0 3 5 1 7 rfl a A u r g))
  (fun y=>w e s 2 4 8 3 6 rfl y m x h p)))
  (fun v=>w e s 0 3 7 1 5 rfl a v r u d)))
  (fun t=>w e s 0 3 6 1 7 rfl a h t r g)))))
  (fun o=>b e 2 6 (fun p=>b e 1 6 (fun q=>b e 1 8 (fun r=>w e s 1 6 2 5 8 rfl q p i j r)
  (fun r=>b e 1 7 (fun t=>w e s 0 4 7 1 6 rfl f n t q c)
  (fun t=>b e 3 7 (fun u=>b e 2 4 (fun v=>b e 3 5 (fun x=>w e s 2 4 7 3 5 rfl v n u x i)
  (fun x=>b e 1 5 (fun y=>w e s 0 2 5 1 6 rfl z i y q c)
  (fun y=>w e s 0 3 5 1 7 rfl a x y t g)))
  (fun v=>w e s 1 7 2 4 8 rfl t o v m r))
  (fun u=>w e s 1 7 3 6 8 rfl t u h l r))))
  (fun q=>b e 1 7 (fun r=>b e 1 5 (fun t=>b e 2 4 (fun u=>w e s 1 5 2 4 7 rfl t i u n r)
  (fun u=>b e 1 4 (fun v=>w e s 0 2 5 1 4 rfl z i t v f)
  (fun v=>b e 3 8 (fun x=>b e 2 8 (fun y=>b e 1 3 (fun A=>w e s 1 3 8 2 5 rfl A x y i t)
  (fun A=>w e s 1 3 6 8 4 rfl A h l m v))
  (fun y=>w e s 1 4 2 8 6 rfl v u y l q))
  (fun x=>w e s 1 4 8 3 6 rfl v m x h q))))
  (fun t=>w e s 0 3 6 1 5 rfl a h q t d))
  (fun r=>w e s 0 3 6 1 7 rfl a h q r g)))
  (fun p=>w e s 0 3 6 2 7 rfl a h p o g)))
  (fun n=>b e 3 7 (fun o=>b e 3 8 (fun p=>b e 2 7 (fun q=>w e s 2 5 8 3 7 rfl i j p o q)
  (fun q=>b e 2 6 (fun r=>b e 1 4 (fun t=>b e 1 5 (fun u=>w e s 0 2 5 1 4 rfl z i u t f)
  (fun u=>b e 1 6 (fun v=>w e s 0 2 6 1 4 rfl z r v t f)
  (fun v=>w e s 0 3 6 1 5 rfl a h v u d)))
  (fun t=>b e 1 5 (fun u=>b e 1 7 (fun v=>w e s 1 5 8 3 7 rfl u j p o v)
  (fun v=>b e 1 6 (fun x=>w e s 0 2 5 1 6 rfl z i u x c)
  (fun x=>w e s 0 3 6 1 7 rfl a h x v g)))
  (fun u=>w e s 0 5 1 4 7 rfl d u t n g)))
  (fun r=>w e s 0 3 6 2 7 rfl a h r q g)))
  (fun p=>w e s 0 3 8 4 7 rfl a p m n g))
  (fun o=>w e s 3 6 8 4 7 rfl h l m n o)))))
  (fun j=>b e 6 8 (fun l=>b e 1 5 (fun m=>b e 1 6 (fun n=>w e s 0 2 5 1 6 rfl z i m n c)
  (fun n=>b e 1 7 (fun o=>b e 1 4 (fun p=>w e s 0 2 5 1 4 rfl z i m p f)
  (fun p=>b e 4 7 (fun q=>b e 2 4 (fun r=>w e s 1 5 2 4 7 rfl m i r q o)
  (fun r=>b e 5 7 (fun t=>w e s 0 2 5 7 4 rfl z i t q f)
  (fun t=>b e 3 8 (fun u=>b e 2 6 (fun v=>b e 3 5 (fun x=>w e s 2 5 3 8 6 rfl i x u l v)
  (fun x=>b e 1 8 (fun y=>w e s 1 5 2 6 8 rfl m i v l y)
  (fun y=>w e s 1 6 3 5 8 rfl n h x j y)))
  (fun v=>b e 1 3 (fun x=>b e 4 8 (fun y=>w e s 1 3 8 4 7 rfl x u y q o)
  (fun y=>b e 2 7 (fun A=>b e 4 6 (fun B=>w e s 0 2 7 4 6 rfl z A q B c)
  (fun B=>b e 3 5 (fun C=>w e s 1 3 5 2 7 rfl x C i A o)
  (fun C=>w e s 3 5 8 4 6 rfl C j y B h)))
  (fun A=>w e s 0 3 6 2 7 rfl a h v A g)))
  (fun x=>w e s 1 3 6 2 4 rfl x h v r p)))
  (fun u=>w e s 0 3 8 5 7 rfl a u j t g))))
  (fun q=>b e 3 7 (fun r=>b e 4 8 (fun t=>b e 1 3 (fun u=>b e 2 7 (fun v=>w e s 1 3 7 2 5 rfl u r v i m)
  (fun v=>b e 2 6 (fun x=>w e s 0 2 6 8 4 rfl z x l t f)
  (fun x=>w e s 0 3 6 2 7 rfl a h x v g)))
  (fun u=>w e s 0 3 1 4 7 rfl a u p q g))
  (fun t=>w e s 0 5 8 4 7 rfl d j t q g))
  (fun r=>w e s 1 4 7 3 6 rfl p q r h n))))
  (fun o=>w e s 0 3 6 1 7 rfl a h n o g)))
  (fun m=>b e 1 6 (fun n=>b e 1 7 (fun o=>b e 4 7 (fun p=>w e s 0 4 7 1 6 rfl f p o n c)
  (fun p=>b e 4 8 (fun q=>b e 1 4 (fun r=>b e 1 8 (fun t=>w e s 0 4 1 8 6 rfl f r t l c)
  (fun t=>b e 3 8 (fun u=>b e 1 3 (fun v=>b e 4 6 (fun x=>w e s 1 3 8 4 6 rfl v u q x n)
  (fun x=>w e s 0 3 6 4 7 rfl a h x p g))
  (fun v=>w e s 0 3 1 8 5 rfl a v t j d))
  (fun u=>w e s 0 3 8 1 5 rfl a u t m d)))
  (fun r=>w e s 0 5 1 4 7 rfl d m r p g))
  (fun q=>w e s 0 5 8 4 7 rfl d j q p g)))
  (fun o=>b e 1 8 (fun p=>b e 4 8 (fun q=>w e s 0 4 8 1 6 rfl f q p n c)
  (fun q=>b e 4 7 (fun r=>b e 1 4 (fun t=>w e s 0 4 1 8 6 rfl f t p l c)
  (fun t=>b e 5 7 (fun u=>w e s 0 2 5 7 4 rfl z i u r f)
  (fun u=>w e s 1 4 8 5 7 rfl t q j u o)))
  (fun r=>w e s 0 5 8 4 7 rfl d j q r g)))
  (fun p=>w e s 0 5 8 1 7 rfl d j p o g)))
  (fun n=>w e s 0 3 6 1 5 rfl a h n m d)))
  (fun l=>w e s 0 3 6 8 5 rfl a h l j d)))
  (fun i=>b e 2 6 (fun j=>b e 4 7 (fun l=>b e 2 7 (fun m=>w e s 0 4 7 2 6 rfl f l m j c)
  (fun m=>b e 3 7 (fun n=>b e 3 5 (fun o=>b e 2 8 (fun p=>b e 4 8 (fun q=>w e s 0 4 8 2 6 rfl f q p j c)
  (fun q=>b e 1 6 (fun r=>b e 1 7 (fun t=>w e s 0 4 7 1 6 rfl f l t r c)
  (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 6 rfl z p u r c)
  (fun u=>b e 2 4 (fun v=>b e 3 8 (fun x=>w e s 2 4 7 3 8 rfl v l n x p)
  (fun x=>w e s 0 3 8 1 7 rfl a x u t g))
  (fun v=>w e s 1 7 2 4 8 rfl t m v q u))))
  (fun r=>b e 1 7 (fun t=>b e 1 5 (fun u=>b e 1 4 (fun v=>w e s 1 4 7 3 5 rfl v l n o u)
  (fun v=>b e 3 8 (fun x=>b e 2 4 (fun y=>w e s 2 4 7 3 8 rfl y l n x p)
  (fun y=>b e 5 8 (fun A=>w e s 1 5 8 3 7 rfl u A x n t)
  (fun A=>b e 5 7 (fun B=>b e 1 8 (fun C=>w e s 1 5 7 3 8 rfl u B n x C)
  (fun C=>w e s 1 4 2 5 8 rfl v y i A C))
  (fun B=>w e s 2 4 8 5 7 rfl y q A B m))))
  (fun x=>w e s 1 4 8 3 6 rfl v q x h r)))
  (fun u=>w e s 0 3 6 1 5 rfl a h r u d))
  (fun t=>w e s 0 3 6 1 7 rfl a h r t g))))
  (fun p=>b e 5 8 (fun q=>b e 4 8 (fun r=>w e s 3 5 8 4 7 rfl o q r l n)
  (fun r=>b e 3 8 (fun t=>b e 1 7 (fun u=>b e 1 5 (fun v=>w e s 1 5 8 3 7 rfl v q t n u)
  (fun v=>b e 1 6 (fun x=>w e s 0 4 7 1 6 rfl f l u x c)
  (fun x=>w e s 0 3 6 1 5 rfl a h x v d)))
  (fun u=>b e 1 4 (fun v=>b e 1 8 (fun x=>w e s 1 4 7 3 8 rfl v l n t x)
  (fun x=>b e 2 4 (fun y=>b e 1 5 (fun A=>w e s 1 4 7 3 5 rfl v l n o A)
  (fun A=>b e 1 6 (fun B=>w e s 0 2 4 1 6 rfl z y v B c)
  (fun B=>w e s 0 3 6 1 5 rfl a h B A d)))
  (fun y=>w e s 1 7 2 4 8 rfl u m y r x)))
  (fun v=>w e s 1 4 8 2 7 rfl v r p m u)))
  (fun t=>w e s 0 3 8 2 5 rfl a t p i d)))
  (fun q=>w e s 0 5 8 2 7 rfl d q p m g)))
  (fun o=>w e s 0 3 5 2 7 rfl a o i m g))
  (fun n=>w e s 0 3 7 2 5 rfl a n m i d)))
  (fun l=>b e 2 4 (fun m=>b e 4 6 (fun n=>b e 2 8 (fun o=>b e 4 8 (fun p=>w e s 0 2 8 4 6 rfl z o p n c)
  (fun p=>b e 5 8 (fun q=>b e 6 8 (fun r=>w e s 0 2 8 6 4 rfl z o r n f)
  (fun r=>b e 3 7 (fun t=>b e 3 8 (fun u=>b e 1 4 (fun v=>b e 1 5 (fun x=>w e s 1 4 2 8 5 rfl v m o q x)
  (fun x=>b e 1 6 (fun y=>w e s 0 2 4 1 6 rfl z m v y c)
  (fun y=>w e s 0 3 6 1 5 rfl a h y x d)))
  (fun v=>b e 1 3 (fun x=>b e 1 6 (fun y=>w e s 1 3 8 2 6 rfl x u o j y)
  (fun y=>b e 1 7 (fun A=>b e 1 5 (fun B=>w e s 1 5 8 3 7 rfl B q u t A)
  (fun B=>w e s 0 3 6 1 5 rfl a h y B d))
  (fun A=>w e s 0 3 6 1 7 rfl a h y A g)))
  (fun x=>w e s 0 3 1 4 7 rfl a x v l g)))
  (fun u=>w e s 0 3 8 4 7 rfl a u p l g))
  (fun t=>w e s 3 6 8 4 7 rfl h r p l t)))
  (fun q=>w e s 0 5 8 4 7 rfl d q p l g)))
  (fun o=>b e 3 8 (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>b e 1 6 (fun t=>w e s 0 2 7 1 6 rfl z q r t c)
  (fun t=>b e 1 4 (fun u=>w e s 0 2 7 1 4 rfl z q r u f)
  (fun u=>b e 3 7 (fun v=>b e 6 8 (fun x=>w e s 2 6 8 3 7 rfl j x p v q)
  (fun x=>b e 1 5 (fun y=>b e 5 8 (fun A=>w e s 1 5 8 3 7 rfl y A p v r)
  (fun A=>w e s 0 3 6 8 5 rfl a h x A d))
  (fun y=>w e s 0 3 6 1 5 rfl a h t y d)))
  (fun v=>w e s 1 4 7 3 6 rfl u l v h t))))
  (fun r=>b e 1 6 (fun t=>b e 1 4 (fun u=>w e s 0 2 4 1 6 rfl z m u t c)
  (fun u=>b e 1 5 (fun v=>b e 5 7 (fun x=>w e s 1 5 7 2 6 rfl v x q j t)
  (fun x=>b e 4 8 (fun y=>b e 1 8 (fun A=>w e s 0 4 8 1 6 rfl f y A t c)
  (fun A=>w e s 1 7 5 2 8 rfl r x i o A))
  (fun y=>w e s 2 5 7 4 8 rfl i x l y o)))
  (fun v=>w e s 0 5 1 4 7 rfl d v u l g)))
  (fun t=>w e s 0 3 6 1 7 rfl a h t r g)))
  (fun q=>b e 5 8 (fun r=>b e 3 7 (fun t=>b e 3 5 (fun u=>b e 1 4 (fun v=>b e 1 6 (fun x=>w e s 0 2 4 1 6 rfl z m v x c)
  (fun x=>b e 1 7 (fun y=>b e 1 5 (fun A=>w e s 1 5 8 3 7 rfl A r p t y)
  (fun A=>w e s 0 3 6 1 5 rfl a h x A d))
  (fun y=>w e s 0 3 6 1 7 rfl a h x y g)))
  (fun v=>b e 1 8 (fun x=>b e 1 7 (fun y=>w e s 1 7 3 5 8 rfl y t u r x)
  (fun y=>b e 4 8 (fun A=>b e 1 6 (fun B=>w e s 0 4 8 1 6 rfl f A x B c)
  (fun B=>w e s 0 3 6 1 7 rfl a h B y g))
  (fun A=>w e s 1 4 8 2 7 rfl v A o q y)))
  (fun x=>w e s 1 4 7 2 8 rfl v l q o x)))
  (fun u=>w e s 0 3 5 2 7 rfl a u i q g))
  (fun t=>w e s 0 3 7 2 5 rfl a t q i d))
  (fun r=>w e s 0 5 8 2 7 rfl d r o q g)))
  (fun p=>w e s 0 3 8 2 5 rfl a p o i d)))
  (fun n=>w e s 0 3 6 4 7 rfl a h n l g))
  (fun m=>w e s 0 5 2 4 7 rfl d i m l g)))
  (fun j=>w e s 0 3 6 2 5 rfl a h j i d)))))
  (fun f=>b e 0 7 (fun g=>b e 1 7 (fun h=>b e 2 5 (fun i=>b e 1 5 (fun j=>w e s 0 2 5 1 7 rfl z i j h g)
  (fun j=>b e 3 6 (fun l=>b e 1 3 (fun m=>w e s 0 6 3 1 7 rfl c l m h g)
  (fun m=>b e 3 5 (fun n=>w e s 0 2 5 3 6 rfl z i n l c)
  (fun n=>b e 1 4 (fun o=>b e 4 6 (fun p=>w e s 0 6 4 1 7 rfl c p o h g)
  (fun p=>b e 1 6 (fun q=>b e 4 7 (fun r=>w e s 0 6 1 4 7 rfl c q o r g)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 1 6 rfl z t h q c)
  (fun t=>b e 6 8 (fun u=>b e 5 8 (fun v=>w e s 0 2 5 8 6 rfl z i v u c)
  (fun v=>b e 1 8 (fun x=>w e s 0 6 8 1 7 rfl c u x h g)
  (fun x=>w e s 0 3 1 8 5 rfl a m x v d)))
  (fun u=>b e 2 8 (fun v=>b e 3 8 (fun x=>w e s 0 2 8 3 6 rfl z v x l c)
  (fun x=>w e s 0 3 8 6 4 rfl a x u p f))
  (fun v=>w e s 2 7 4 6 8 rfl t r p u v)))))
  (fun q=>w e s 0 3 1 6 4 rfl a m q p f)))
  (fun o=>w e s 0 3 5 1 4 rfl a n j o f))))
  (fun l=>b e 1 6 (fun m=>b e 2 7 (fun n=>w e s 0 2 7 1 6 rfl z n h m c)
  (fun n=>b e 2 6 (fun o=>w e s 0 2 6 1 7 rfl z o m h g)
  (fun o=>b e 2 4 (fun p=>b e 1 4 (fun q=>w e s 0 2 4 1 6 rfl z p q m c)
  (fun q=>b e 3 5 (fun r=>b e 3 7 (fun t=>w e s 0 2 5 3 7 rfl z i r t g)
  (fun t=>b e 1 8 (fun u=>b e 6 8 (fun v=>w e s 0 6 8 1 7 rfl c v u h g)
  (fun v=>b e 2 8 (fun x=>w e s 0 2 8 1 6 rfl z x u m c)
  (fun x=>w e s 2 7 3 6 8 rfl n t l v x)))
  (fun u=>b e 4 8 (fun v=>b e 3 8 (fun x=>w e s 2 4 8 3 5 rfl p v x r i)
  (fun x=>w e s 0 3 8 1 4 rfl a x u q f))
  (fun v=>w e s 0 4 8 1 5 rfl f v u j d))))
  (fun r=>w e s 0 3 5 1 4 rfl a r j q f)))
  (fun p=>w e s 0 3 6 2 4 rfl a l o p f))))
  (fun m=>w e s 0 3 6 1 5 rfl a l m j d))))
  (fun i=>b e 2 8 (fun j=>b e 1 8 (fun l=>w e s 0 2 8 1 7 rfl z j l h g)
  (fun l=>b e 3 6 (fun m=>b e 1 3 (fun n=>w e s 0 6 3 1 7 rfl c m n h g)
  (fun n=>b e 5 8 (fun o=>b e 4 8 (fun p=>b e 4 7 (fun q=>w e s 0 2 8 4 7 rfl z j p q g)
  (fun q=>b e 2 7 (fun r=>b e 1 5 (fun t=>w e s 1 5 8 2 7 rfl t o j r h)
  (fun t=>b e 1 4 (fun u=>w e s 1 4 8 2 7 rfl u p j r h)
  (fun u=>b e 3 5 (fun v=>b e 4 6 (fun x=>w e s 0 2 8 4 6 rfl z j p x c)
  (fun x=>b e 2 6 (fun y=>w e s 2 6 3 5 8 rfl y m v o j)
  (fun y=>w e s 0 4 6 2 5 rfl f x y i d)))
  (fun v=>w e s 0 3 5 1 4 rfl a v t u f))))
  (fun r=>w e s 0 4 7 2 5 rfl f q r i d)))
  (fun p=>w e s 0 3 1 8 4 rfl a n l p f))
  (fun o=>w e s 0 3 1 8 5 rfl a n l o d)))
  (fun m=>b e 2 6 (fun n=>b e 1 6 (fun o=>w e s 0 2 6 1 7 rfl z n o h g)
  (fun o=>b e 1 5 (fun p=>b e 1 4 (fun q=>b e 4 6 (fun r=>w e s 0 6 4 1 7 rfl c r q h g)
  (fun r=>b e 3 5 (fun t=>b e 2 4 (fun u=>w e s 0 2 4 1 7 rfl z u q h g)
  (fun u=>b e 2 7 (fun v=>b e 5 8 (fun x=>w e s 1 5 8 2 7 rfl p x j v h)
  (fun x=>b e 6 8 (fun y=>w e s 0 6 8 2 7 rfl c y j v g)
  (fun y=>w e s 0 3 6 8 5 rfl a m y x d)))
  (fun v=>b e 3 7 (fun x=>b e 4 7 (fun y=>w e s 1 4 7 3 5 rfl q y x t p)
  (fun y=>w e s 0 4 7 2 5 rfl f y v i d))
  (fun x=>w e s 0 3 7 2 4 rfl a x v u f))))
  (fun t=>w e s 0 4 6 3 5 rfl f r m t d)))
  (fun q=>w e s 0 3 6 1 4 rfl a m o q f))
  (fun p=>w e s 0 3 6 1 5 rfl a m o p d)))
  (fun n=>w e s 0 3 6 2 5 rfl a m n i d))))
  (fun j=>b e 4 8 (fun l=>b e 3 8 (fun m=>b e 3 6 (fun n=>b e 1 3 (fun o=>w e s 0 6 3 1 7 rfl c n o h g)
  (fun o=>b e 3 7 (fun p=>b e 1 4 (fun q=>w e s 1 4 8 3 7 rfl q l m p h)
  (fun q=>b e 6 8 (fun r=>w e s 0 6 8 3 7 rfl c r m p g)
  (fun r=>b e 3 5 (fun t=>b e 5 7 (fun u=>w e s 0 6 3 5 7 rfl c n t u g)
  (fun u=>b e 2 7 (fun v=>w e s 0 2 7 3 6 rfl z v p n c)
  (fun v=>b e 4 7 (fun x=>b e 5 8 (fun y=>w e s 3 5 8 4 7 rfl t y l x p)
  (fun y=>b e 2 6 (fun A=>w e s 0 2 6 3 7 rfl z A n p g)
  (fun A=>w e s 2 6 8 5 7 rfl A r y u v)))
  (fun x=>w e s 0 4 7 2 5 rfl f x v i d))))
  (fun t=>w e s 0 4 1 3 5 rfl f q o t d))))
  (fun p=>b e 2 7 (fun q=>b e 1 6 (fun r=>w e s 0 2 7 1 6 rfl z q h r c)
  (fun r=>b e 4 6 (fun t=>b e 2 4 (fun u=>w e s 0 6 4 2 7 rfl c t u q g)
  (fun u=>b e 3 5 (fun v=>b e 5 8 (fun x=>w e s 3 5 8 4 6 rfl v x l t n)
  (fun x=>w e s 0 4 2 8 5 rfl f u j x d))
  (fun v=>w e s 0 3 5 2 4 rfl a v i u f)))
  (fun t=>w e s 0 3 1 6 4 rfl a o r t f)))
  (fun q=>w e s 0 3 7 2 5 rfl a p q i d))))
  (fun n=>b e 2 6 (fun o=>b e 1 6 (fun p=>w e s 0 2 6 1 7 rfl z o p h g)
  (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>b e 3 7 (fun t=>w e s 1 4 8 3 7 rfl r l m t h)
  (fun t=>b e 3 5 (fun u=>w e s 1 4 8 3 5 rfl r l m u q)
  (fun u=>b e 6 8 (fun v=>b e 4 7 (fun x=>w e s 0 6 8 4 7 rfl c v l x g)
  (fun x=>w e s 0 4 7 3 5 rfl f x t u d))
  (fun v=>w e s 2 5 3 6 8 rfl i u n v j))))
  (fun r=>w e s 0 3 6 1 4 rfl a n p r f))
  (fun q=>w e s 0 3 6 1 5 rfl a n p q d)))
  (fun o=>w e s 0 3 6 2 5 rfl a n o i d)))
  (fun m=>w e s 0 3 8 2 5 rfl a m j i d))
  (fun l=>w e s 0 4 8 2 5 rfl f l j i d))))
  (fun h=>b e 4 7 (fun i=>b e 3 7 (fun j=>b e 3 6 (fun l=>b e 2 7 (fun m=>w e s 0 2 7 3 6 rfl z m j l c)
  (fun m=>b e 2 6 (fun n=>w e s 0 2 6 3 7 rfl z n l j g)
  (fun n=>b e 5 7 (fun o=>b e 3 5 (fun p=>w e s 0 6 3 5 7 rfl c l p o g)
  (fun p=>b e 2 8 (fun q=>b e 5 8 (fun r=>w e s 0 2 8 5 7 rfl z q r o g)
  (fun r=>b e 4 8 (fun t=>w e s 0 2 8 4 7 rfl z q t i g)
  (fun t=>w e s 0 3 5 8 4 rfl a p r t f)))
  (fun q=>b e 1 6 (fun r=>b e 1 5 (fun t=>w e s 0 6 1 5 7 rfl c r t o g)
  (fun t=>b e 1 4 (fun u=>w e s 0 6 1 4 7 rfl c r u i g)
  (fun u=>w e s 0 3 5 1 4 rfl a p t u f)))
  (fun r=>b e 6 8 (fun t=>b e 5 8 (fun u=>w e s 0 6 8 5 7 rfl c t u o g)
  (fun u=>b e 4 8 (fun v=>w e s 0 6 8 4 7 rfl c t v i g)
  (fun v=>w e s 0 3 5 8 4 rfl a p u v f)))
  (fun t=>w e s 1 6 8 2 7 rfl r t q m h)))))
  (fun o=>b e 2 4 (fun p=>b e 1 4 (fun q=>b e 1 6 (fun r=>w e s 0 2 4 1 6 rfl z p q r c)
  (fun r=>b e 2 5 (fun t=>b e 3 5 (fun u=>w e s 0 2 5 3 6 rfl z t u l c)
  (fun u=>b e 6 8 (fun v=>b e 4 8 (fun x=>w e s 0 2 4 8 6 rfl z p x v c)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 6 rfl z t y v c)
  (fun y=>w e s 0 3 5 8 4 rfl a u y x f)))
  (fun v=>b e 5 8 (fun x=>b e 1 8 (fun y=>w e s 1 4 2 5 8 rfl q p t x y)
  (fun y=>w e s 1 7 2 6 8 rfl h m n v y))
  (fun x=>w e s 1 6 8 5 7 rfl r v x o h))))
  (fun t=>w e s 1 6 2 5 7 rfl r n t o h)))
  (fun q=>w e s 0 4 1 7 5 rfl f q h o d))
  (fun p=>w e s 0 4 2 7 5 rfl f p m o d)))))
  (fun l=>b e 1 6 (fun m=>b e 1 4 (fun n=>w e s 0 6 1 4 7 rfl c m n i g)
  (fun n=>b e 1 3 (fun o=>w e s 0 6 1 3 7 rfl c m o j g)
  (fun o=>b e 5 7 (fun p=>b e 1 5 (fun q=>w e s 0 6 1 5 7 rfl c m q p g)
  (fun q=>b e 3 5 (fun r=>b e 2 5 (fun t=>w e s 0 2 5 3 7 rfl z t r j g)
  (fun t=>b e 2 6 (fun u=>b e 2 4 (fun v=>w e s 0 6 2 4 7 rfl c u v i g)
  (fun v=>b e 2 8 (fun x=>b e 5 8 (fun y=>w e s 0 2 8 5 7 rfl z x y p g)
  (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 6 rfl z x A m c)
  (fun A=>w e s 0 3 1 8 5 rfl a o A y d)))
  (fun x=>b e 3 8 (fun y=>b e 4 8 (fun A=>w e s 3 5 7 4 8 rfl r p i A y)
  (fun A=>w e s 0 4 8 2 5 rfl f A x t d))
  (fun y=>w e s 0 3 8 2 4 rfl a y x v f))))
  (fun u=>w e s 0 3 6 2 5 rfl a l u t d)))
  (fun r=>w e s 0 3 5 1 4 rfl a r q n f)))
  (fun p=>w e s 0 3 1 7 5 rfl a o h p d))))
  (fun m=>b e 1 5 (fun n=>b e 1 4 (fun o=>b e 3 5 (fun p=>w e s 1 4 7 3 5 rfl o i j p n)
  (fun p=>b e 5 7 (fun q=>b e 4 6 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 4 6 rfl z t i r c)
  (fun t=>b e 2 6 (fun u=>w e s 0 2 6 4 7 rfl z u r i g)
  (fun u=>b e 2 5 (fun v=>b e 5 8 (fun x=>b e 6 8 (fun y=>w e s 0 2 5 8 6 rfl z v x y c)
  (fun y=>b e 2 8 (fun A=>w e s 0 2 8 5 7 rfl z A x q g)
  (fun A=>w e s 1 6 8 2 7 rfl m y A t h)))
  (fun x=>b e 2 8 (fun y=>b e 4 8 (fun A=>w e s 0 2 8 4 6 rfl z y A r c)
  (fun A=>w e s 0 3 5 8 4 rfl a p x A f))
  (fun y=>w e s 2 6 3 5 8 rfl u l p x y)))
  (fun v=>w e s 0 3 6 2 5 rfl a l u v d))))
  (fun r=>w e s 0 4 6 3 5 rfl f r l p d))
  (fun q=>w e s 1 6 3 5 7 rfl m l p q h)))
  (fun o=>w e s 0 3 6 1 4 rfl a l m o f))
  (fun n=>w e s 0 3 6 1 5 rfl a l m n d))))
  (fun j=>b e 1 5 (fun l=>b e 1 4 (fun m=>b e 1 6 (fun n=>w e s 0 6 1 4 7 rfl c n m i g)
  (fun n=>b e 2 5 (fun o=>b e 2 7 (fun p=>w e s 1 4 7 2 5 rfl m i p o l)
  (fun p=>b e 2 4 (fun q=>b e 2 6 (fun r=>w e s 0 6 2 4 7 rfl c r q i g)
  (fun r=>b e 1 3 (fun t=>b e 3 5 (fun u=>w e s 1 3 5 2 4 rfl t u o q m)
  (fun u=>b e 6 8 (fun v=>b e 4 8 (fun x=>w e s 0 2 4 8 6 rfl z q x v c)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 6 rfl z o y v c)
  (fun y=>w e s 0 3 5 8 4 rfl a u y x f)))
  (fun v=>b e 3 8 (fun x=>b e 2 8 (fun y=>w e s 1 3 8 2 4 rfl t x y q m)
  (fun y=>w e s 1 6 8 2 7 rfl n v y p h))
  (fun x=>w e s 1 6 8 3 7 rfl n v x j h))))
  (fun t=>w e s 1 3 7 2 6 rfl t j p r n)))
  (fun q=>w e s 0 3 7 2 4 rfl a j p q f)))
  (fun o=>b e 2 7 (fun p=>b e 4 6 (fun q=>w e s 0 2 7 4 6 rfl z p i q c)
  (fun q=>b e 2 6 (fun r=>b e 2 4 (fun t=>w e s 0 6 2 4 7 rfl c r t i g)
  (fun t=>b e 3 5 (fun u=>b e 2 8 (fun v=>b e 1 8 (fun x=>w e s 1 4 7 2 8 rfl m i p v x)
  (fun x=>b e 6 8 (fun y=>w e s 0 6 8 2 7 rfl c y v p g)
  (fun y=>b e 5 8 (fun A=>b e 3 6 (fun B=>w e s 2 6 3 5 8 rfl r B u A v)
  (fun B=>w e s 1 7 3 6 8 rfl h j B y x))
  (fun A=>w e s 0 4 6 8 5 rfl f q y A d))))
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 1 4 8 3 5 rfl m y x u l)
  (fun y=>w e s 0 4 8 2 5 rfl f y v o d))
  (fun x=>w e s 0 3 8 2 4 rfl a x v t f)))
  (fun u=>w e s 0 3 5 2 4 rfl a u o t f)))
  (fun r=>w e s 0 4 6 2 5 rfl f q r o d)))
  (fun p=>w e s 0 3 7 2 5 rfl a j p o d))))
  (fun m=>w e s 0 3 7 1 4 rfl a j h m f))
  (fun l=>w e s 0 3 7 1 5 rfl a j h l d)))
  (fun i=>b e 1 5 (fun j=>b e 1 3 (fun l=>b e 2 5 (fun m=>b e 1 6 (fun n=>w e s 0 2 5 1 6 rfl z m j n c)
  (fun n=>b e 3 6 (fun o=>b e 2 6 (fun p=>w e s 1 3 6 2 5 rfl l o p m j)
  (fun p=>b e 2 4 (fun q=>b e 3 5 (fun r=>w e s 0 2 5 3 6 rfl z m r o c)
  (fun r=>b e 3 7 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 3 6 rfl z u t o c)
  (fun u=>b e 6 8 (fun v=>b e 5 8 (fun x=>w e s 0 2 5 8 6 rfl z m x v c)
  (fun x=>b e 4 8 (fun y=>w e s 0 2 4 8 6 rfl z q y v c)
  (fun y=>w e s 0 3 5 8 4 rfl a r x y f)))
  (fun v=>b e 4 8 (fun x=>b e 1 8 (fun y=>w e s 1 5 2 4 8 rfl j m q x y)
  (fun y=>w e s 1 7 2 6 8 rfl h u p v y))
  (fun x=>w e s 1 6 8 4 7 rfl n v x i h))))
  (fun t=>w e s 0 4 7 3 5 rfl f i t r d)))
  (fun q=>w e s 1 6 2 4 7 rfl n p q i h)))
  (fun o=>b e 1 4 (fun p=>b e 6 8 (fun q=>b e 5 8 (fun r=>w e s 0 2 5 8 6 rfl z m r q c)
  (fun r=>b e 2 4 (fun t=>b e 3 5 (fun u=>w e s 1 3 5 2 4 rfl l u m t p)
  (fun u=>b e 4 8 (fun v=>w e s 0 2 4 8 6 rfl z t v q c)
  (fun v=>w e s 0 3 5 8 4 rfl a u r v f)))
  (fun t=>b e 2 6 (fun u=>b e 1 8 (fun v=>w e s 1 5 2 6 8 rfl j m u q v)
  (fun v=>b e 2 8 (fun x=>b e 4 8 (fun y=>w e s 1 4 8 2 5 rfl p y x m j)
  (fun y=>b e 2 7 (fun A=>w e s 0 6 8 2 7 rfl c q x A g)
  (fun A=>w e s 1 7 2 4 8 rfl h A t y v)))
  (fun x=>w e s 0 4 2 8 5 rfl f t x r d)))
  (fun u=>w e s 0 3 6 2 4 rfl a o u t f))))
  (fun q=>b e 4 8 (fun r=>b e 2 8 (fun t=>w e s 1 4 8 2 5 rfl p r t m j)
  (fun t=>b e 2 7 (fun u=>b e 3 7 (fun v=>w e s 1 3 7 2 5 rfl l v u m j)
  (fun v=>b e 3 8 (fun x=>b e 3 5 (fun y=>w e s 1 4 8 3 5 rfl p r x y j)
  (fun y=>w e s 0 4 7 3 5 rfl f i v y d))
  (fun x=>w e s 1 6 8 3 7 rfl n q x v h)))
  (fun u=>w e s 1 6 8 2 7 rfl n q t u h)))
  (fun r=>w e s 0 3 6 8 4 rfl a o q r f)))
  (fun p=>w e s 0 3 6 1 4 rfl a o n p f))))
  (fun m=>b e 2 7 (fun n=>b e 3 7 (fun o=>b e 1 6 (fun p=>w e s 0 6 1 3 7 rfl c p l o g)
  (fun p=>b e 3 6 (fun q=>w e s 0 2 7 3 6 rfl z n o q c)
  (fun q=>b e 1 4 (fun r=>b e 2 4 (fun t=>w e s 1 3 7 2 4 rfl l o n t r)
  (fun t=>b e 3 5 (fun u=>b e 2 8 (fun v=>b e 5 8 (fun x=>w e s 2 7 3 5 8 rfl n o u x v)
  (fun x=>b e 6 8 (fun y=>w e s 0 6 8 2 7 rfl c y v n g)
  (fun y=>w e s 0 3 6 8 5 rfl a q y x d)))
  (fun v=>b e 4 8 (fun x=>b e 3 8 (fun y=>w e s 1 4 8 3 5 rfl r x y u j)
  (fun y=>w e s 0 3 8 2 4 rfl a y v t f))
  (fun x=>w e s 0 4 8 2 5 rfl f x v m d)))
  (fun u=>w e s 0 3 5 2 4 rfl a u m t f)))
  (fun r=>w e s 0 3 6 1 4 rfl a q p r f))))
  (fun o=>b e 3 5 (fun p=>b e 1 4 (fun q=>b e 2 8 (fun r=>b e 6 8 (fun t=>w e s 0 6 8 2 7 rfl c t r n g)
  (fun t=>b e 3 6 (fun u=>b e 4 6 (fun v=>w e s 1 4 6 3 5 rfl q v u p j)
  (fun v=>b e 3 8 (fun x=>w e s 0 2 8 3 6 rfl z r x u c)
  (fun x=>w e s 0 3 8 6 4 rfl a x t v f)))
  (fun u=>b e 4 8 (fun v=>b e 5 8 (fun x=>w e s 1 3 5 8 4 rfl l p x v q)
  (fun x=>w e s 0 3 6 8 5 rfl a u t x d))
  (fun v=>w e s 0 3 6 8 4 rfl a u t v f))))
  (fun r=>b e 4 8 (fun t=>b e 3 8 (fun u=>w e s 1 4 8 3 5 rfl q t u p j)
  (fun u=>w e s 0 3 8 2 5 rfl a u r m d))
  (fun t=>w e s 0 4 8 2 5 rfl f t r m d)))
  (fun q=>w e s 0 3 7 1 4 rfl a o h q f))
  (fun p=>w e s 0 4 7 3 5 rfl f i o p d)))
  (fun n=>w e s 0 4 7 2 5 rfl f i n m d)))
  (fun l=>w e s 0 3 1 7 4 rfl a l h i f))
  (fun j=>w e s 0 4 7 1 5 rfl f i h j d))))
  (fun g=>b e 3 6 (fun h=>b e 3 8 (fun i=>b e 2 8 (fun j=>w e s 0 2 8 3 6 rfl z j i h c)
  (fun j=>b e 2 7 (fun l=>b e 3 7 (fun m=>w e s 0 2 7 3 6 rfl z l m h c)
  (fun m=>b e 1 7 (fun n=>b e 1 6 (fun o=>w e s 0 2 7 1 6 rfl z l n o c)
  (fun o=>b e 1 3 (fun p=>b e 2 6 (fun q=>w e s 1 3 6 2 7 rfl p h q l n)
  (fun q=>b e 2 5 (fun r=>b e 3 5 (fun t=>w e s 0 2 5 3 6 rfl z r t h c)
  (fun t=>b e 4 7 (fun u=>b e 4 8 (fun v=>w e s 1 3 8 4 7 rfl p i v u n)
  (fun v=>b e 1 4 (fun x=>b e 1 5 (fun y=>w e s 1 4 7 2 5 rfl x u l r y)
  (fun y=>b e 5 8 (fun A=>b e 1 8 (fun B=>w e s 1 7 2 5 8 rfl n l r A B)
  (fun B=>w e s 0 4 8 1 5 rfl f v B y d))
  (fun A=>w e s 0 3 5 8 4 rfl a t A v f)))
  (fun x=>w e s 1 4 8 2 6 rfl x v j q o)))
  (fun u=>w e s 0 4 7 3 5 rfl f u m t d)))
  (fun r=>b e 4 8 (fun t=>b e 4 7 (fun u=>w e s 1 3 8 4 7 rfl p i t u n)
  (fun u=>b e 2 4 (fun v=>b e 1 8 (fun x=>w e s 1 7 2 4 8 rfl n l v t x)
  (fun x=>b e 5 8 (fun y=>b e 5 7 (fun A=>w e s 1 3 8 5 7 rfl p i y A n)
  (fun A=>b e 4 6 (fun B=>b e 3 5 (fun C=>w e s 3 5 8 4 6 rfl C y t B h)
  (fun C=>w e s 0 3 5 7 4 rfl a C A u f))
  (fun B=>w e s 0 4 6 2 5 rfl f B q r d)))
  (fun y=>w e s 1 6 2 5 8 rfl o q r y x)))
  (fun v=>w e s 0 5 2 4 7 rfl d r v u g)))
  (fun t=>w e s 0 4 8 2 5 rfl f t j r d))))
  (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>b e 4 6 (fun t=>b e 3 5 (fun u=>w e s 1 4 6 3 5 rfl r t h u q)
  (fun u=>b e 4 7 (fun v=>w e s 0 2 7 4 6 rfl z l v t c)
  (fun v=>w e s 0 4 7 3 5 rfl f v m u d)))
  (fun t=>w e s 0 3 1 6 4 rfl a p o t f))
  (fun r=>w e s 0 4 1 3 7 rfl f r p m g))
  (fun q=>w e s 0 5 1 3 7 rfl d q p m g))))
  (fun n=>b e 1 5 (fun o=>b e 1 4 (fun p=>b e 2 5 (fun q=>b e 4 7 (fun r=>w e s 1 4 7 2 5 rfl p r l q o)
  (fun r=>b e 3 5 (fun t=>w e s 0 2 5 3 6 rfl z q t h c)
  (fun t=>w e s 0 4 7 3 5 rfl f r m t d)))
  (fun q=>b e 4 8 (fun r=>b e 1 6 (fun t=>w e s 1 4 8 3 6 rfl p r i h t)
  (fun t=>b e 3 5 (fun u=>w e s 1 4 8 3 5 rfl p r i u o)
  (fun u=>b e 4 7 (fun v=>b e 4 6 (fun x=>w e s 0 2 7 4 6 rfl z l v x c)
  (fun x=>w e s 0 4 6 1 7 rfl f x t n g))
  (fun v=>w e s 0 4 7 3 5 rfl f v m u d))))
  (fun r=>w e s 0 4 8 2 5 rfl f r j q d)))
  (fun p=>w e s 0 3 7 1 4 rfl a m n p f))
  (fun o=>w e s 0 3 7 1 5 rfl a m n o d))))
  (fun l=>b e 5 8 (fun m=>b e 4 8 (fun n=>b e 2 5 (fun o=>b e 2 6 (fun p=>w e s 2 5 8 3 6 rfl o m i h p)
  (fun p=>b e 4 6 (fun q=>b e 3 5 (fun r=>w e s 0 2 5 3 6 rfl z o r h c)
  (fun r=>b e 6 8 (fun t=>w e s 0 2 5 8 6 rfl z o m t c)
  (fun t=>b e 1 4 (fun u=>b e 1 6 (fun v=>w e s 1 4 8 3 6 rfl u n i h v)
  (fun v=>b e 1 7 (fun x=>b e 5 7 (fun y=>w e s 1 4 8 5 7 rfl u n m y x)
  (fun y=>b e 1 5 (fun A=>b e 4 7 (fun B=>w e s 1 5 8 4 7 rfl A m n B x)
  (fun B=>w e s 0 3 5 7 4 rfl a r y B f))
  (fun A=>w e s 1 5 7 2 6 rfl A y l p v)))
  (fun x=>w e s 1 6 8 2 7 rfl v t j l x)))
  (fun u=>b e 1 3 (fun v=>b e 1 6 (fun x=>w e s 1 3 8 4 6 rfl v i n q x)
  (fun x=>b e 1 7 (fun y=>b e 4 7 (fun A=>w e s 1 3 6 4 7 rfl v h q A y)
  (fun A=>w e s 1 4 7 2 6 rfl u A l p x))
  (fun y=>w e s 1 6 8 2 7 rfl x t j l y)))
  (fun v=>w e s 0 4 1 3 5 rfl f u v r d)))))
  (fun q=>w e s 0 4 6 2 7 rfl f q p l g)))
  (fun o=>b e 4 7 (fun p=>b e 3 7 (fun q=>b e 3 5 (fun r=>w e s 3 5 8 4 7 rfl r m n p q)
  (fun r=>w e s 0 3 5 2 7 rfl a r o l g))
  (fun q=>w e s 0 3 7 2 5 rfl a q l o d))
  (fun p=>w e s 0 4 7 2 5 rfl f p l o d)))
  (fun n=>w e s 0 4 8 2 7 rfl f n j l g))
  (fun m=>w e s 0 5 8 2 7 rfl d m j l g))))
  (fun i=>b e 3 7 (fun j=>b e 2 7 (fun l=>w e s 0 2 7 3 6 rfl z l j h c)
  (fun l=>b e 2 8 (fun m=>b e 1 8 (fun n=>b e 1 6 (fun o=>w e s 0 2 8 1 6 rfl z m n o c)
  (fun o=>b e 3 5 (fun p=>b e 2 5 (fun q=>w e s 0 2 5 3 6 rfl z q p h c)
  (fun q=>b e 4 7 (fun r=>b e 4 6 (fun t=>b e 5 7 (fun u=>w e s 3 5 7 4 6 rfl p u r t h)
  (fun u=>b e 2 4 (fun v=>b e 2 6 (fun x=>w e s 2 4 7 3 6 rfl v r j h x)
  (fun x=>b e 1 7 (fun y=>w e s 1 7 4 2 8 rfl y r v m n)
  (fun y=>w e s 1 6 2 5 7 rfl o x q u y)))
  (fun v=>w e s 0 4 2 5 7 rfl f v q u g)))
  (fun t=>b e 6 8 (fun u=>b e 1 7 (fun v=>w e s 1 7 3 6 8 rfl v j h u n)
  (fun v=>w e s 0 4 6 1 7 rfl f t o v g))
  (fun u=>w e s 0 3 8 6 4 rfl a i u t f)))
  (fun r=>w e s 0 4 7 2 5 rfl f r l q d)))
  (fun p=>b e 4 8 (fun q=>b e 4 6 (fun r=>w e s 0 2 8 4 6 rfl z m q r c)
  (fun r=>b e 2 6 (fun t=>b e 1 3 (fun u=>w e s 1 3 6 2 8 rfl u h t m n)
  (fun u=>w e s 0 3 1 6 4 rfl a u o r f))
  (fun t=>w e s 0 4 6 2 7 rfl f r t l g)))
  (fun q=>w e s 0 4 8 3 5 rfl f q i p d))))
  (fun n=>b e 1 7 (fun o=>b e 1 5 (fun p=>b e 1 4 (fun q=>b e 4 6 (fun r=>w e s 1 4 6 3 7 rfl q r h j o)
  (fun r=>b e 2 6 (fun t=>b e 2 5 (fun u=>b e 3 5 (fun v=>w e s 0 2 5 3 6 rfl z u v h c)
  (fun v=>b e 4 8 (fun x=>w e s 1 4 8 2 5 rfl q x m u p)
  (fun x=>w e s 0 4 8 3 5 rfl f x i v d)))
  (fun u=>b e 4 7 (fun v=>b e 2 4 (fun x=>w e s 2 4 7 3 6 rfl x v j h t)
  (fun x=>b e 3 5 (fun y=>w e s 1 4 7 3 5 rfl q v j y p)
  (fun y=>w e s 0 3 5 2 4 rfl a y u x f)))
  (fun v=>w e s 0 4 7 2 5 rfl f v l u d)))
  (fun t=>w e s 0 4 6 2 7 rfl f r t l g)))
  (fun q=>w e s 0 3 8 1 4 rfl a i n q f))
  (fun p=>w e s 0 3 8 1 5 rfl a i n p d))
  (fun o=>w e s 0 3 8 1 7 rfl a i n o g)))
  (fun m=>w e s 0 3 8 2 7 rfl a i m l g)))
  (fun j=>b e 5 8 (fun l=>b e 4 8 (fun m=>b e 2 5 (fun n=>b e 6 8 (fun o=>w e s 0 2 5 8 6 rfl z n l o c)
  (fun o=>b e 4 6 (fun p=>b e 3 5 (fun q=>w e s 0 2 5 3 6 rfl z n q h c)
  (fun q=>b e 2 6 (fun r=>w e s 2 5 8 4 6 rfl n l m p r)
  (fun r=>b e 2 7 (fun t=>b e 4 7 (fun u=>w e s 0 2 7 4 6 rfl z t u p c)
  (fun u=>w e s 0 4 7 3 5 rfl f u j q d))
  (fun t=>w e s 2 6 8 3 7 rfl r o i j t))))
  (fun p=>w e s 0 3 8 6 4 rfl a i o p f)))
  (fun n=>b e 2 8 (fun o=>b e 2 7 (fun p=>b e 4 6 (fun q=>w e s 0 2 8 4 6 rfl z o m q c)
  (fun q=>b e 2 6 (fun r=>b e 3 5 (fun t=>w e s 2 6 3 5 8 rfl r h t l o)
  (fun t=>b e 4 7 (fun u=>b e 6 8 (fun v=>w e s 2 6 8 4 7 rfl r v m u p)
  (fun v=>w e s 0 3 8 6 4 rfl a i v q f))
  (fun u=>w e s 0 4 7 3 5 rfl f u j t d)))
  (fun r=>w e s 0 4 6 2 5 rfl f q r n d)))
  (fun p=>w e s 0 3 7 2 5 rfl a j p n d))
  (fun o=>w e s 0 3 8 2 5 rfl a i o n d)))
  (fun m=>w e s 0 4 8 3 7 rfl f m i j g))
  (fun l=>w e s 0 5 8 3 7 rfl d l i j g))))
  (fun h=>b e 4 6 (fun i=>b e 4 8 (fun j=>b e 2 8 (fun l=>w e s 0 2 8 4 6 rfl z l j i c)
  (fun l=>b e 5 8 (fun m=>b e 2 5 (fun n=>b e 2 6 (fun o=>w e s 2 5 8 4 6 rfl n m j i o)
  (fun o=>b e 2 7 (fun p=>b e 4 7 (fun q=>w e s 0 2 7 4 6 rfl z p q i c)
  (fun q=>b e 2 4 (fun r=>b e 5 7 (fun t=>w e s 2 4 8 5 7 rfl r j m t p)
  (fun t=>b e 3 5 (fun u=>b e 1 7 (fun v=>b e 1 8 (fun x=>w e s 1 7 2 4 8 rfl v p r j x)
  (fun x=>b e 1 3 (fun y=>w e s 1 3 5 2 7 rfl y u n p v)
  (fun y=>w e s 1 3 6 2 8 rfl y h o l x)))
  (fun v=>b e 1 5 (fun x=>b e 1 6 (fun y=>w e s 0 2 5 1 6 rfl z n x y c)
  (fun y=>w e s 0 3 6 1 7 rfl a h y v g))
  (fun x=>w e s 0 4 7 1 5 rfl f q v x d)))
  (fun u=>w e s 0 3 5 7 4 rfl a u t q f)))
  (fun r=>w e s 0 3 6 2 4 rfl a h o r f)))
  (fun p=>w e s 0 3 6 2 7 rfl a h o p g)))
  (fun n=>b e 3 8 (fun o=>b e 2 6 (fun p=>b e 1 7 (fun q=>b e 4 7 (fun r=>b e 1 5 (fun t=>w e s 1 5 8 4 7 rfl t m j r q)
  (fun t=>b e 1 3 (fun u=>w e s 1 3 8 4 7 rfl u o j r q)
  (fun u=>b e 3 7 (fun v=>b e 6 8 (fun x=>w e s 3 7 4 6 8 rfl v r i x o)
  (fun x=>b e 3 5 (fun y=>w e s 3 5 8 4 7 rfl y m j r v)
  (fun y=>w e s 2 5 3 6 8 rfl n y h x l)))
  (fun v=>w e s 0 5 1 3 7 rfl d t u v g))))
  (fun r=>b e 2 7 (fun t=>b e 1 6 (fun u=>w e s 0 2 7 1 6 rfl z t q u c)
  (fun u=>b e 1 4 (fun v=>w e s 1 4 6 2 7 rfl v i p t q)
  (fun v=>w e s 0 3 6 1 4 rfl a h u v f)))
  (fun t=>w e s 0 4 7 2 5 rfl f r t n d)))
  (fun q=>b e 1 6 (fun r=>b e 1 5 (fun t=>w e s 1 5 8 4 6 rfl t m j i r)
  (fun t=>b e 1 3 (fun u=>w e s 1 3 8 4 6 rfl u o j i r)
  (fun u=>b e 3 5 (fun v=>b e 3 7 (fun x=>b e 4 7 (fun y=>w e s 3 5 8 4 7 rfl v m j y x)
  (fun y=>w e s 0 3 1 7 4 rfl a u q y f))
  (fun x=>w e s 0 3 7 1 5 rfl a x q t d))
  (fun v=>w e s 0 3 5 1 7 rfl a v t q g))))
  (fun r=>w e s 0 3 6 1 7 rfl a h r q g)))
  (fun p=>w e s 0 3 6 2 5 rfl a h p n d))
  (fun o=>w e s 0 3 8 2 5 rfl a o l n d)))
  (fun m=>b e 2 4 (fun n=>b e 6 8 (fun o=>w e s 0 2 4 8 6 rfl z n j o c)
  (fun o=>w e s 0 3 6 8 5 rfl a h o m d))
  (fun n=>w e s 0 4 2 8 5 rfl f n l m d))))
  (fun j=>b e 6 8 (fun l=>b e 5 8 (fun m=>b e 2 5 (fun n=>w e s 0 2 5 8 6 rfl z n m l c)
  (fun n=>b e 2 8 (fun o=>b e 2 6 (fun p=>b e 4 7 (fun q=>b e 5 7 (fun r=>w e s 4 6 8 5 7 rfl i l m r q)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 4 6 rfl z t q i c)
  (fun t=>b e 2 4 (fun u=>b e 3 7 (fun v=>b e 3 8 (fun x=>w e s 2 4 7 3 8 rfl u q v x o)
  (fun x=>b e 3 5 (fun y=>b e 1 8 (fun A=>b e 1 7 (fun B=>w e s 1 7 3 5 8 rfl B v y m A)
  (fun B=>b e 1 6 (fun C=>w e s 0 2 8 1 6 rfl z o A C c)
  (fun C=>w e s 0 3 6 1 7 rfl a h C B g)))
  (fun A=>b e 1 7 (fun B=>b e 1 6 (fun C=>w e s 1 6 2 4 7 rfl C p u q B)
  (fun C=>b e 1 4 (fun D=>b e 1 5 (fun E=>w e s 1 4 2 8 5 rfl D u o m E)
  (fun E=>w e s 0 3 6 1 5 rfl a h C E d))
  (fun D=>w e s 0 3 6 1 4 rfl a h C D f)))
  (fun B=>w e s 0 3 8 1 7 rfl a x A B g)))
  (fun y=>w e s 0 3 5 2 7 rfl a y n t g)))
  (fun v=>w e s 0 3 7 2 5 rfl a v t n d))
  (fun u=>w e s 0 4 2 5 7 rfl f u n r g))))
  (fun q=>b e 2 4 (fun r=>b e 2 7 (fun t=>b e 3 8 (fun u=>b e 3 7 (fun v=>w e s 2 6 8 3 7 rfl p l u v t)
  (fun v=>b e 1 4 (fun x=>b e 1 5 (fun y=>w e s 1 4 2 8 5 rfl x r o m y)
  (fun y=>b e 1 8 (fun A=>w e s 1 4 2 6 8 rfl x r p l A)
  (fun A=>w e s 0 4 8 1 5 rfl f j A y d)))
  (fun x=>b e 1 6 (fun y=>b e 1 7 (fun A=>w e s 0 2 7 1 6 rfl z t A y c)
  (fun A=>w e s 0 3 7 1 4 rfl a v A x f))
  (fun y=>w e s 0 3 6 1 4 rfl a h y x f))))
  (fun u=>w e s 0 3 8 4 7 rfl a u j q g))
  (fun t=>w e s 0 4 7 2 5 rfl f q t n d))
  (fun r=>w e s 0 5 2 4 7 rfl d n r q g)))
  (fun p=>w e s 0 3 6 2 5 rfl a h p n d))
  (fun o=>w e s 0 4 8 2 5 rfl f j o n d)))
  (fun m=>b e 4 7 (fun n=>b e 5 7 (fun o=>b e 3 5 (fun p=>b e 2 7 (fun q=>w e s 0 2 7 4 6 rfl z q n i c)
  (fun q=>b e 2 8 (fun r=>b e 2 6 (fun t=>b e 2 5 (fun u=>w e s 2 5 7 4 6 rfl u o n i t)
  (fun u=>b e 3 7 (fun v=>b e 3 8 (fun x=>w e s 3 7 4 6 8 rfl v n i l x)
  (fun x=>b e 1 8 (fun y=>b e 1 4 (fun A=>w e s 1 4 6 2 8 rfl A i t r y)
  (fun A=>b e 1 6 (fun B=>w e s 0 2 8 1 6 rfl z r y B c)
  (fun B=>w e s 0 3 6 1 4 rfl a h B A f)))
  (fun y=>b e 1 5 (fun A=>b e 1 6 (fun B=>w e s 1 5 7 4 6 rfl A o n i B)
  (fun B=>b e 1 4 (fun C=>w e s 1 4 7 3 5 rfl C n v p A)
  (fun C=>w e s 0 3 6 1 4 rfl a h B C f)))
  (fun A=>w e s 0 3 8 1 5 rfl a x y A d))))
  (fun v=>w e s 0 3 7 2 5 rfl a v q u d)))
  (fun t=>w e s 0 3 6 2 7 rfl a h t q g))
  (fun r=>w e s 0 4 8 2 7 rfl f j r q g)))
  (fun p=>w e s 0 3 5 8 4 rfl a p m j f))
  (fun o=>w e s 0 4 8 5 7 rfl f j m o g))
  (fun n=>w e s 0 5 8 4 7 rfl d m j n g)))
  (fun l=>w e s 0 3 6 8 4 rfl a h l j f)))
  (fun i=>b e 3 7 (fun j=>b e 3 5 (fun l=>b e 4 7 (fun m=>b e 5 8 (fun n=>b e 4 8 (fun o=>w e s 3 5 8 4 7 rfl l n o m j)
  (fun o=>b e 6 8 (fun p=>b e 2 5 (fun q=>w e s 0 2 5 8 6 rfl z q n p c)
  (fun q=>b e 2 8 (fun r=>b e 1 6 (fun t=>b e 1 3 (fun u=>w e s 1 3 5 8 6 rfl u l n p t)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 6 rfl z r v t c)
  (fun v=>w e s 0 3 1 8 4 rfl a u v o f)))
  (fun t=>b e 1 5 (fun u=>b e 1 4 (fun v=>w e s 1 4 7 3 5 rfl v m j l u)
  (fun v=>w e s 0 3 6 1 4 rfl a h t v f))
  (fun u=>w e s 0 3 6 1 5 rfl a h t u d)))
  (fun r=>w e s 0 4 8 2 5 rfl f o r q d)))
  (fun p=>w e s 0 3 6 8 4 rfl a h p o f)))
  (fun n=>b e 6 8 (fun o=>b e 1 6 (fun p=>b e 2 6 (fun q=>b e 3 8 (fun r=>b e 2 7 (fun t=>w e s 2 6 8 3 7 rfl q o r j t)
  (fun t=>b e 1 7 (fun u=>w e s 1 6 8 3 7 rfl p o r j u)
  (fun u=>b e 1 8 (fun v=>b e 2 8 (fun x=>w e s 0 2 8 1 6 rfl z x v p c)
  (fun x=>w e s 0 5 8 2 7 rfl d n x t g))
  (fun v=>w e s 0 5 8 1 7 rfl d n v u g))))
  (fun r=>b e 1 8 (fun t=>b e 2 8 (fun u=>w e s 0 2 8 1 6 rfl z u t p c)
  (fun u=>b e 2 4 (fun v=>b e 2 5 (fun x=>w e s 2 4 7 3 5 rfl v m j l x)
  (fun x=>w e s 0 3 8 2 5 rfl a r u x d))
  (fun v=>w e s 0 3 8 2 4 rfl a r u v f)))
  (fun t=>b e 1 4 (fun u=>b e 1 5 (fun v=>w e s 1 4 7 3 5 rfl u m j l v)
  (fun v=>w e s 0 3 8 1 5 rfl a r t v d))
  (fun u=>w e s 0 3 8 1 4 rfl a r t u f))))
  (fun q=>b e 2 5 (fun r=>b e 2 4 (fun t=>w e s 2 4 7 3 5 rfl t m j l r)
  (fun t=>w e s 0 3 6 2 4 rfl a h q t f))
  (fun r=>w e s 0 3 6 2 5 rfl a h q r d)))
  (fun p=>b e 1 5 (fun q=>b e 1 4 (fun r=>w e s 1 4 7 3 5 rfl r m j l q)
  (fun r=>w e s 0 3 6 1 4 rfl a h p r f))
  (fun q=>w e s 0 3 6 1 5 rfl a h p q d)))
  (fun o=>w e s 0 3 6 8 5 rfl a h o n d)))
  (fun m=>w e s 0 3 6 4 7 rfl a h i m g))
  (fun l=>w e s 0 4 6 3 5 rfl f i h l d))
  (fun j=>w e s 0 4 6 3 7 rfl f i h j g)))))))
  (fun c=>b e 0 5 (fun d=>b e 0 4 (fun f=>b e 0 7 (fun g=>b e 1 4 (fun h=>b e 1 5 (fun i=>b e 4 7 (fun j=>w e s 0 5 1 4 7 rfl d i h j g)
  (fun j=>b e 5 7 (fun l=>w e s 0 4 1 5 7 rfl f h i l g)
  (fun l=>b e 2 5 (fun m=>w e s 0 2 5 1 4 rfl z m i h f)
  (fun m=>b e 2 4 (fun n=>w e s 0 2 4 1 5 rfl z n h i d)
  (fun n=>b e 2 6 (fun o=>b e 1 6 (fun p=>w e s 0 2 6 1 4 rfl z o p h f)
  (fun p=>b e 3 7 (fun q=>b e 5 8 (fun r=>b e 3 8 (fun t=>w e s 0 5 8 3 7 rfl d r t q g)
  (fun t=>b e 1 8 (fun u=>w e s 0 4 1 8 5 rfl f h u r d)
  (fun u=>w e s 0 3 8 1 6 rfl a t u p c)))
  (fun r=>b e 2 8 (fun t=>b e 3 8 (fun u=>w e s 0 2 8 3 7 rfl z t u q g)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 4 rfl z t v h f)
  (fun v=>w e s 0 3 8 1 6 rfl a u v p c)))
  (fun t=>w e s 2 4 7 5 8 rfl n j l r t)))
  (fun q=>b e 3 5 (fun r=>b e 1 3 (fun t=>w e s 0 4 1 3 5 rfl f h t r d)
  (fun t=>b e 4 6 (fun u=>b e 3 6 (fun v=>w e s 0 2 6 3 5 rfl z o v r d)
  (fun v=>b e 2 7 (fun x=>w e s 0 4 6 2 7 rfl f u o x g)
  (fun x=>b e 1 8 (fun y=>b e 2 8 (fun A=>w e s 0 2 8 1 4 rfl z A y h f)
  (fun A=>b e 6 8 (fun B=>b e 4 8 (fun C=>w e s 0 2 6 8 4 rfl z o B C f)
  (fun C=>w e s 2 5 7 4 8 rfl m l j C A))
  (fun B=>w e s 2 7 3 6 8 rfl x q v B A)))
  (fun y=>b e 5 8 (fun A=>b e 6 8 (fun B=>w e s 0 2 6 8 5 rfl z o B A d)
  (fun B=>w e s 0 3 1 8 6 rfl a t y B c))
  (fun A=>w e s 1 3 7 5 8 rfl t q l A y)))))
  (fun u=>w e s 0 3 7 4 6 rfl a q j u c)))
  (fun r=>w e s 2 4 7 3 5 rfl n j q r m))))
  (fun o=>b e 4 6 (fun p=>b e 1 6 (fun q=>w e s 0 4 6 1 5 rfl f p q i d)
  (fun q=>b e 1 7 (fun r=>b e 3 5 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 1 4 rfl z u r h f)
  (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>w e s 0 4 1 8 5 rfl f h v x d)
  (fun x=>b e 4 8 (fun y=>w e s 0 4 8 1 5 rfl f y v i d)
  (fun y=>w e s 2 4 8 5 7 rfl n y x l u)))
  (fun v=>b e 4 8 (fun x=>b e 3 8 (fun y=>w e s 0 4 8 3 5 rfl f x y t d)
  (fun y=>w e s 0 3 8 1 6 rfl a y v q c))
  (fun x=>w e s 1 6 2 4 8 rfl q o n x v))))
  (fun t=>w e s 0 3 5 2 6 rfl a t m o c))
  (fun r=>w e s 1 6 2 4 7 rfl q o n j r)))
  (fun p=>w e s 2 5 7 4 6 rfl m l j p o)))))))
  (fun i=>b e 5 8 (fun j=>b e 1 8 (fun l=>w e s 0 4 1 8 5 rfl f h l j d)
  (fun l=>b e 4 8 (fun m=>b e 4 7 (fun n=>w e s 0 5 8 4 7 rfl d j m n g)
  (fun n=>b e 5 7 (fun o=>w e s 0 4 8 5 7 rfl f m j o g)
  (fun o=>b e 2 5 (fun p=>w e s 0 2 5 8 4 rfl z p j m f)
  (fun p=>b e 2 4 (fun q=>w e s 0 2 4 8 5 rfl z q m j d)
  (fun q=>b e 1 7 (fun r=>b e 2 7 (fun t=>w e s 0 2 7 1 4 rfl z t r h f)
  (fun t=>b e 2 8 (fun u=>b e 2 6 (fun v=>b e 1 6 (fun x=>w e s 0 2 6 1 4 rfl z v x h f)
  (fun x=>b e 3 8 (fun y=>b e 3 5 (fun A=>w e s 0 2 8 3 5 rfl z u y A d)
  (fun A=>w e s 0 3 5 1 6 rfl a A i x c))
  (fun y=>w e s 0 3 8 1 6 rfl a y l x c)))
  (fun v=>b e 4 6 (fun x=>b e 1 6 (fun y=>w e s 0 4 6 1 7 rfl f x y r g)
  (fun y=>w e s 1 5 7 2 6 rfl i o t v y))
  (fun x=>w e s 2 5 7 4 6 rfl p o n x v)))
  (fun u=>w e s 1 5 7 2 8 rfl i o t u l)))
  (fun r=>w e s 1 5 2 4 7 rfl i p q n r))))))
  (fun m=>b e 2 6 (fun n=>b e 6 8 (fun o=>w e s 0 2 6 8 5 rfl z n o j d)
  (fun o=>b e 1 3 (fun p=>b e 3 5 (fun q=>w e s 0 4 1 3 5 rfl f h p q d)
  (fun q=>b e 1 6 (fun r=>w e s 0 2 6 1 4 rfl z n r h f)
  (fun r=>w e s 0 3 5 1 6 rfl a q i r c)))
  (fun p=>w e s 0 3 1 8 6 rfl a p l o c)))
  (fun n=>b e 3 7 (fun o=>b e 3 8 (fun p=>w e s 0 5 8 3 7 rfl d j p o g)
  (fun p=>b e 1 3 (fun q=>w e s 0 4 1 3 7 rfl f h q o g)
  (fun q=>b e 4 6 (fun r=>b e 6 8 (fun t=>w e s 0 4 6 8 5 rfl f r t j d)
  (fun t=>w e s 0 3 1 8 6 rfl a q l t c))
  (fun r=>w e s 0 3 8 4 6 rfl a p m r c))))
  (fun o=>b e 2 7 (fun p=>b e 2 8 (fun q=>w e s 0 5 8 2 7 rfl d j q p g)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 4 rfl z p r h f)
  (fun r=>b e 2 5 (fun t=>b e 4 7 (fun u=>w e s 0 4 7 2 5 rfl f u p t d)
  (fun u=>b e 2 4 (fun v=>b e 5 7 (fun x=>w e s 0 4 2 5 7 rfl f v t x g)
  (fun x=>w e s 1 5 7 4 8 rfl i x u m l))
  (fun v=>w e s 1 7 4 2 8 rfl r u v q l)))
  (fun t=>b e 5 7 (fun u=>b e 2 4 (fun v=>w e s 0 4 2 7 5 rfl f v p u d)
  (fun v=>w e s 1 5 2 4 8 rfl i t v m l))
  (fun u=>w e s 1 7 5 2 8 rfl r u t q l)))))
  (fun p=>w e s 0 3 7 2 6 rfl a o p n c))))))
  (fun j=>b e 1 7 (fun l=>b e 5 7 (fun m=>w e s 0 4 1 7 5 rfl f h l m d)
  (fun m=>b e 2 7 (fun n=>w e s 0 2 7 1 4 rfl z n l h f)
  (fun n=>b e 2 4 (fun o=>w e s 0 2 4 1 7 rfl z o h l g)
  (fun o=>b e 4 8 (fun p=>b e 1 8 (fun q=>w e s 0 4 8 1 7 rfl f p q l g)
  (fun q=>b e 2 8 (fun r=>b e 2 5 (fun t=>w e s 0 4 8 2 5 rfl f p r t d)
  (fun t=>b e 4 7 (fun u=>w e s 0 2 8 4 7 rfl z r p u g)
  (fun u=>b e 3 7 (fun v=>b e 3 8 (fun x=>w e s 0 2 8 3 7 rfl z r x v g)
  (fun x=>b e 1 3 (fun y=>w e s 0 4 1 3 7 rfl f h y v g)
  (fun y=>b e 1 6 (fun A=>b e 2 6 (fun B=>w e s 0 2 6 1 4 rfl z B A h f)
  (fun B=>b e 6 8 (fun C=>b e 4 6 (fun D=>w e s 0 2 8 6 4 rfl z r C D f)
  (fun D=>w e s 2 5 7 4 6 rfl t m u D B))
  (fun C=>w e s 0 3 1 8 6 rfl a y q C c)))
  (fun A=>w e s 0 3 8 1 6 rfl a x q A c))))
  (fun v=>b e 3 8 (fun x=>b e 3 5 (fun y=>w e s 0 2 8 3 5 rfl z r x y d)
  (fun y=>w e s 2 4 7 3 5 rfl o u v y t))
  (fun x=>w e s 1 5 7 3 8 rfl i m v x q)))))
  (fun r=>w e s 1 5 7 2 8 rfl i m n r q)))
  (fun p=>w e s 2 4 8 5 7 rfl o p j m n)))))
  (fun l=>b e 3 7 (fun m=>b e 1 3 (fun n=>w e s 0 4 1 3 7 rfl f h n m g)
  (fun n=>b e 2 6 (fun o=>b e 3 6 (fun p=>w e s 0 2 6 3 7 rfl z o p m g)
  (fun p=>b e 6 8 (fun q=>b e 4 8 (fun r=>w e s 0 2 6 8 4 rfl z o q r f)
  (fun r=>b e 4 7 (fun t=>b e 3 5 (fun u=>w e s 0 4 7 3 5 rfl f t m u d)
  (fun u=>b e 4 6 (fun v=>w e s 0 2 6 4 7 rfl z o v t g)
  (fun v=>w e s 3 5 8 4 6 rfl u j r v p)))
  (fun t=>w e s 1 5 8 4 7 rfl i j r t l)))
  (fun q=>w e s 1 3 6 8 5 rfl n p q j i)))
  (fun o=>b e 2 5 (fun p=>b e 3 5 (fun q=>w e s 0 2 5 3 7 rfl z p q m g)
  (fun q=>b e 6 8 (fun r=>b e 1 6 (fun t=>b e 2 8 (fun u=>b e 4 8 (fun v=>w e s 0 4 8 2 5 rfl f v u p d)
  (fun v=>b e 4 7 (fun x=>b e 3 6 (fun y=>w e s 1 4 7 3 6 rfl h x m y t)
  (fun y=>b e 4 6 (fun A=>w e s 0 2 8 6 4 rfl z u r A f)
  (fun A=>w e s 3 5 8 4 6 rfl q j v A y)))
  (fun x=>w e s 1 5 8 4 7 rfl i j v x l)))
  (fun u=>b e 2 7 (fun v=>b e 4 7 (fun x=>w e s 0 4 7 2 5 rfl f x v p d)
  (fun x=>b e 4 8 (fun y=>b e 3 8 (fun A=>w e s 0 4 8 3 7 rfl f y A m g)
  (fun A=>w e s 0 3 8 2 6 rfl a A u o c))
  (fun y=>w e s 1 5 8 4 7 rfl i j y x l)))
  (fun v=>w e s 1 5 8 2 7 rfl i j u v l)))
  (fun t=>w e s 0 3 5 1 6 rfl a q i t c))
  (fun r=>w e s 0 3 5 8 6 rfl a q j r c)))
  (fun p=>b e 3 6 (fun q=>b e 4 6 (fun r=>w e s 0 4 6 3 7 rfl f r q m g)
  (fun r=>b e 4 8 (fun t=>b e 3 8 (fun u=>w e s 0 4 8 3 7 rfl f t u m g)
  (fun u=>b e 2 8 (fun v=>b e 2 7 (fun x=>w e s 0 4 8 2 7 rfl f t v x g)
  (fun x=>b e 1 8 (fun y=>w e s 0 2 8 1 4 rfl z v y h f)
  (fun y=>w e s 1 7 2 5 8 rfl l x p j y)))
  (fun v=>w e s 0 3 8 2 6 rfl a u v o c)))
  (fun t=>w e s 2 5 8 4 6 rfl p j t r o)))
  (fun q=>w e s 1 3 6 2 5 rfl n q o p i)))))
  (fun m=>b e 3 8 (fun n=>b e 1 6 (fun o=>b e 2 6 (fun p=>w e s 0 2 6 1 4 rfl z p o h f)
  (fun p=>b e 2 7 (fun q=>b e 4 7 (fun r=>b e 2 5 (fun t=>w e s 0 4 7 2 5 rfl f r q t d)
  (fun t=>b e 3 5 (fun u=>b e 4 8 (fun v=>w e s 0 4 8 3 5 rfl f v n u d)
  (fun v=>b e 4 6 (fun x=>b e 3 6 (fun y=>w e s 0 4 6 3 5 rfl f x y u d)
  (fun y=>b e 1 3 (fun A=>w e s 0 4 1 3 5 rfl f h A u d)
  (fun A=>w e s 1 3 6 2 5 rfl A y p t i)))
  (fun x=>w e s 2 5 8 4 6 rfl t j v x p)))
  (fun u=>w e s 0 3 5 2 6 rfl a u t p c)))
  (fun r=>b e 4 8 (fun t=>b e 3 6 (fun u=>w e s 1 4 8 3 6 rfl h t n u o)
  (fun u=>b e 3 5 (fun v=>w e s 0 4 8 3 5 rfl f t n v d)
  (fun v=>b e 2 8 (fun x=>w e s 0 4 8 2 7 rfl f t x q g)
  (fun x=>w e s 2 6 3 5 8 rfl p u v j x))))
  (fun t=>w e s 1 5 8 4 7 rfl i j t r l)))
  (fun q=>w e s 0 3 7 2 6 rfl a m q p c)))
  (fun o=>w e s 0 3 7 1 6 rfl a m l o c))
  (fun n=>w e s 1 5 8 3 7 rfl i j n m l))))))
  (fun h=>b e 4 8 (fun i=>b e 5 8 (fun j=>b e 4 7 (fun l=>w e s 0 5 8 4 7 rfl d j i l g)
  (fun l=>b e 5 7 (fun m=>w e s 0 4 8 5 7 rfl f i j m g)
  (fun m=>b e 2 5 (fun n=>w e s 0 2 5 8 4 rfl z n j i f)
  (fun n=>b e 2 4 (fun o=>w e s 0 2 4 8 5 rfl z o i j d)
  (fun o=>b e 1 7 (fun p=>b e 1 8 (fun q=>w e s 0 4 8 1 7 rfl f i q p g)
  (fun q=>b e 2 6 (fun r=>b e 6 8 (fun t=>w e s 0 2 6 8 4 rfl z r t i f)
  (fun t=>b e 1 3 (fun u=>b e 3 5 (fun v=>w e s 0 5 3 1 7 rfl d v u p g)
  (fun v=>b e 3 7 (fun x=>b e 1 5 (fun y=>w e s 0 5 1 3 7 rfl d y u x g)
  (fun y=>b e 1 6 (fun A=>w e s 0 2 6 1 7 rfl z r A p g)
  (fun A=>w e s 0 3 5 1 6 rfl a v y A c)))
  (fun x=>w e s 2 4 7 3 5 rfl o l x v n)))
  (fun u=>w e s 0 3 1 8 6 rfl a u q t c)))
  (fun r=>b e 4 6 (fun t=>b e 6 8 (fun u=>w e s 0 4 6 8 5 rfl f t u j d)
  (fun u=>w e s 1 4 2 6 8 rfl h o r u q))
  (fun t=>w e s 2 5 7 4 6 rfl n m l t r))))
  (fun p=>w e s 1 4 2 5 7 rfl h o n m p))))))
  (fun j=>b e 2 6 (fun l=>b e 6 8 (fun m=>w e s 0 2 6 8 4 rfl z l m i f)
  (fun m=>b e 3 5 (fun n=>b e 3 8 (fun o=>w e s 0 4 8 3 5 rfl f i o n d)
  (fun o=>b e 3 6 (fun p=>w e s 0 2 6 3 5 rfl z l p n d)
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 0 4 7 3 5 rfl f r q n d)
  (fun r=>b e 2 7 (fun t=>w e s 0 2 7 3 5 rfl z t q n d)
  (fun t=>b e 2 5 (fun u=>w e s 0 2 5 3 7 rfl z u n q g)
  (fun u=>b e 1 5 (fun v=>b e 1 3 (fun x=>w e s 0 5 1 3 7 rfl d v x q g)
  (fun x=>b e 1 8 (fun y=>w e s 0 4 8 1 5 rfl f i y v d)
  (fun y=>w e s 0 3 1 8 6 rfl a x y m c)))
  (fun v=>w e s 1 4 7 2 5 rfl h r t u v)))))
  (fun q=>b e 4 6 (fun r=>b e 2 7 (fun t=>w e s 0 4 6 2 7 rfl f r l t g)
  (fun t=>b e 2 5 (fun u=>w e s 0 4 6 2 5 rfl f r l u d)
  (fun u=>w e s 2 5 8 3 7 rfl u j o q t)))
  (fun r=>b e 1 5 (fun t=>b e 1 8 (fun u=>w e s 0 4 8 1 5 rfl f i u t d)
  (fun u=>w e s 1 4 6 3 8 rfl h r p o u))
  (fun t=>w e s 1 4 6 8 5 rfl h r m j t))))))
  (fun n=>w e s 0 3 5 8 6 rfl a n j m c)))
  (fun l=>b e 2 8 (fun m=>b e 2 7 (fun n=>w e s 0 4 8 2 7 rfl f i m n g)
  (fun n=>b e 2 5 (fun o=>w e s 0 4 8 2 5 rfl f i m o d)
  (fun o=>b e 3 7 (fun p=>b e 3 8 (fun q=>w e s 0 2 8 3 7 rfl z m q p g)
  (fun q=>b e 3 6 (fun r=>b e 4 6 (fun t=>w e s 0 4 6 3 7 rfl f t r p g)
  (fun t=>b e 1 5 (fun u=>b e 1 3 (fun v=>w e s 0 5 1 3 7 rfl d u v p g)
  (fun v=>w e s 0 3 1 4 6 rfl a v h t c))
  (fun u=>w e s 1 4 6 2 5 rfl h t l o u)))
  (fun r=>w e s 2 5 8 3 6 rfl o j q r l)))
  (fun p=>w e s 0 3 7 2 6 rfl a p n l c))))
  (fun m=>b e 3 8 (fun n=>b e 3 7 (fun o=>w e s 0 4 8 3 7 rfl f i n o g)
  (fun o=>b e 3 5 (fun p=>w e s 0 4 8 3 5 rfl f i n p d)
  (fun p=>b e 2 7 (fun q=>b e 2 5 (fun r=>b e 4 7 (fun t=>w e s 0 4 7 2 5 rfl f t q r d)
  (fun t=>b e 1 5 (fun u=>b e 1 8 (fun v=>w e s 0 4 8 1 5 rfl f i v u d)
  (fun v=>b e 1 7 (fun x=>w e s 0 2 5 1 7 rfl z r u x g)
  (fun x=>w e s 1 7 3 5 8 rfl x o p j v)))
  (fun u=>w e s 1 4 7 3 5 rfl h t o p u)))
  (fun r=>w e s 0 3 5 2 6 rfl a p r l c))
  (fun q=>w e s 0 3 7 2 6 rfl a o q l c))))
  (fun n=>w e s 0 3 8 2 6 rfl a n m l c)))))
  (fun i=>b e 4 6 (fun j=>b e 2 6 (fun l=>b e 2 7 (fun m=>w e s 0 4 6 2 7 rfl f j l m g)
  (fun m=>b e 2 5 (fun n=>w e s 0 4 6 2 5 rfl f j l n d)
  (fun n=>b e 4 7 (fun o=>w e s 0 2 6 4 7 rfl z l j o g)
  (fun o=>b e 5 8 (fun p=>b e 1 5 (fun q=>b e 6 8 (fun r=>w e s 0 2 6 8 5 rfl z l r p d)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 5 rfl z l t q d)
  (fun t=>b e 1 7 (fun u=>b e 1 8 (fun v=>w e s 0 5 8 1 7 rfl d p v u g)
  (fun v=>b e 2 8 (fun x=>b e 2 4 (fun y=>w e s 0 4 2 8 5 rfl f y x p d)
  (fun y=>b e 3 8 (fun A=>b e 3 7 (fun B=>w e s 0 2 8 3 7 rfl z x A B g)
  (fun B=>b e 3 6 (fun C=>b e 3 5 (fun D=>w e s 0 2 6 3 5 rfl z l C D d)
  (fun D=>w e s 2 4 7 3 5 rfl y o B D n))
  (fun C=>w e s 1 4 7 3 6 rfl h o B C t)))
  (fun A=>w e s 0 3 8 1 6 rfl a A v t c)))
  (fun x=>w e s 1 4 7 2 8 rfl h o m x v)))
  (fun u=>w e s 1 6 8 4 7 rfl t r i o u))))
  (fun q=>w e s 1 4 7 2 5 rfl h o m n q))
  (fun p=>w e s 2 5 8 4 7 rfl n p i o m)))))
  (fun l=>b e 2 8 (fun m=>b e 6 8 (fun n=>w e s 0 2 8 6 4 rfl z m n j f)
  (fun n=>b e 3 7 (fun o=>b e 3 6 (fun p=>w e s 0 4 6 3 7 rfl f j p o g)
  (fun p=>b e 1 3 (fun q=>b e 1 5 (fun r=>w e s 0 5 1 3 7 rfl d r q o g)
  (fun r=>b e 3 8 (fun t=>w e s 0 2 8 3 7 rfl z m t o g)
  (fun t=>b e 2 4 (fun u=>b e 1 6 (fun v=>b e 1 8 (fun x=>w e s 1 6 4 2 8 rfl v j u m x)
  (fun x=>b e 3 5 (fun y=>b e 2 5 (fun A=>w e s 0 2 5 3 7 rfl z A y o g)
  (fun A=>w e s 1 5 2 6 8 rfl r A l n x))
  (fun y=>w e s 1 4 8 3 5 rfl h i t y r)))
  (fun v=>w e s 1 4 8 3 6 rfl h i t p v))
  (fun u=>w e s 2 4 8 3 6 rfl u i t p l))))
  (fun q=>w e s 1 3 6 8 4 rfl q p n i h)))
  (fun o=>b e 2 7 (fun p=>b e 5 8 (fun q=>w e s 0 5 8 2 7 rfl d q m p g)
  (fun q=>b e 3 5 (fun r=>b e 3 6 (fun t=>w e s 0 4 6 3 5 rfl f j t r d)
  (fun t=>b e 5 7 (fun u=>b e 4 7 (fun v=>b e 3 8 (fun x=>w e s 0 2 8 3 5 rfl z m x r d)
  (fun x=>b e 2 5 (fun y=>w e s 0 2 5 7 4 rfl z y u v f)
  (fun y=>w e s 2 5 8 3 6 rfl y q x t l)))
  (fun v=>w e s 3 6 8 4 7 rfl t n i v o))
  (fun u=>w e s 3 6 8 5 7 rfl t n q u o)))
  (fun r=>w e s 0 3 5 8 6 rfl a r q n c)))
  (fun p=>w e s 0 3 7 2 6 rfl a o p l c))))
  (fun m=>b e 1 6 (fun n=>b e 1 7 (fun o=>w e s 0 4 6 1 7 rfl f j n o g)
  (fun o=>b e 2 7 (fun p=>b e 1 5 (fun q=>w e s 0 4 6 1 5 rfl f j n q d)
  (fun q=>b e 2 5 (fun r=>b e 4 7 (fun t=>w e s 0 4 7 2 5 rfl f t p r d)
  (fun t=>b e 5 8 (fun u=>b e 6 8 (fun v=>w e s 0 4 6 8 5 rfl f j v u d)
  (fun v=>b e 3 8 (fun x=>b e 3 7 (fun y=>w e s 0 5 8 3 7 rfl d u x y g)
  (fun y=>b e 3 6 (fun A=>b e 3 5 (fun B=>w e s 0 4 6 3 5 rfl f j A B d)
  (fun B=>w e s 1 4 7 3 5 rfl h t y B q))
  (fun A=>w e s 3 6 8 4 7 rfl A v i t y)))
  (fun x=>w e s 0 3 8 2 6 rfl a x m l c)))
  (fun u=>w e s 1 5 8 4 7 rfl q u i t o)))
  (fun r=>w e s 1 4 8 2 5 rfl h i m r q)))
  (fun p=>w e s 1 4 8 2 7 rfl h i m p o)))
  (fun n=>w e s 1 4 8 2 6 rfl h i m l n))))
  (fun j=>b e 3 8 (fun l=>b e 1 3 (fun m=>b e 3 7 (fun n=>b e 5 8 (fun o=>w e s 0 5 8 3 7 rfl d o l n g)
  (fun o=>b e 1 5 (fun p=>w e s 0 5 1 3 7 rfl d p m n g)
  (fun p=>b e 1 6 (fun q=>b e 6 8 (fun r=>b e 1 7 (fun t=>w e s 1 6 8 3 7 rfl q r l n t)
  (fun t=>b e 4 7 (fun u=>b e 5 7 (fun v=>b e 3 5 (fun x=>w e s 0 4 7 3 5 rfl f u n x d)
  (fun x=>b e 3 6 (fun y=>b e 2 6 (fun A=>w e s 0 2 6 3 7 rfl z A y n g)
  (fun A=>b e 2 5 (fun B=>w e s 0 2 5 7 4 rfl z B v u f)
  (fun B=>w e s 0 3 5 2 6 rfl a x B A c)))
  (fun y=>w e s 1 4 6 3 5 rfl h j y x p)))
  (fun v=>w e s 1 4 8 5 7 rfl h i o v t))
  (fun u=>w e s 1 5 8 4 7 rfl p o i u t)))
  (fun r=>w e s 1 4 6 8 5 rfl h j r o p))
  (fun q=>w e s 1 5 8 4 6 rfl p o i j q))))
  (fun n=>b e 4 7 (fun o=>b e 1 7 (fun p=>b e 3 5 (fun q=>w e s 0 5 3 1 7 rfl d q m p g)
  (fun q=>b e 1 5 (fun r=>w e s 0 4 7 1 5 rfl f o p r d)
  (fun r=>b e 1 6 (fun t=>b e 2 6 (fun u=>w e s 0 2 6 1 7 rfl z u t p g)
  (fun u=>b e 2 5 (fun v=>b e 2 7 (fun x=>w e s 0 4 7 2 5 rfl f o x v d)
  (fun x=>w e s 0 3 7 2 6 rfl a n x u c))
  (fun v=>w e s 0 3 5 2 6 rfl a q v u c)))
  (fun t=>w e s 0 3 5 1 6 rfl a q r t c))))
  (fun p=>b e 3 6 (fun q=>b e 1 6 (fun r=>b e 2 6 (fun t=>b e 2 8 (fun u=>w e s 1 3 8 2 6 rfl m l u t r)
  (fun u=>b e 2 7 (fun v=>b e 2 5 (fun x=>w e s 0 4 7 2 5 rfl f o v x d)
  (fun x=>b e 1 5 (fun y=>w e s 0 2 6 1 5 rfl z t r y d)
  (fun y=>w e s 1 4 8 2 5 rfl h i u x y)))
  (fun v=>w e s 1 4 8 2 7 rfl h i u v p)))
  (fun t=>b e 2 7 (fun u=>b e 2 5 (fun v=>w e s 0 4 7 2 5 rfl f o u v d)
  (fun v=>b e 5 8 (fun x=>b e 1 5 (fun y=>w e s 1 5 8 3 6 rfl y x l q r)
  (fun y=>w e s 1 4 6 2 5 rfl h j t v y))
  (fun x=>w e s 2 5 8 4 6 rfl v x i j t)))
  (fun u=>w e s 0 3 7 2 6 rfl a n u t c)))
  (fun r=>w e s 0 3 7 1 6 rfl a n p r c))
  (fun q=>w e s 1 4 6 3 7 rfl h j q n p)))
  (fun o=>w e s 0 3 7 4 6 rfl a n o j c)))
  (fun m=>w e s 0 3 1 4 6 rfl a m h j c))
  (fun l=>w e s 0 3 8 4 6 rfl a l i j c)))))
  (fun g=>b e 1 4 (fun h=>b e 1 5 (fun i=>b e 2 5 (fun j=>w e s 0 2 5 1 4 rfl z j i h f)
  (fun j=>b e 2 4 (fun l=>w e s 0 2 4 1 5 rfl z l h i d)
  (fun l=>b e 3 5 (fun m=>b e 1 3 (fun n=>w e s 0 4 1 3 5 rfl f h n m d)
  (fun n=>b e 1 7 (fun o=>b e 4 7 (fun p=>w e s 0 4 7 1 5 rfl f p o i d)
  (fun p=>b e 2 6 (fun q=>b e 5 7 (fun r=>w e s 0 4 1 7 5 rfl f h o r d)
  (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 4 rfl z q t h f)
  (fun t=>b e 3 7 (fun u=>b e 5 8 (fun v=>b e 1 8 (fun x=>w e s 0 4 1 8 5 rfl f h x v d)
  (fun x=>b e 3 8 (fun y=>w e s 1 5 8 3 7 rfl i v y u o)
  (fun y=>w e s 0 3 8 1 6 rfl a y x t c)))
  (fun v=>b e 2 8 (fun x=>b e 3 8 (fun y=>w e s 0 2 8 3 5 rfl z x y m d)
  (fun y=>w e s 0 3 8 5 7 rfl a y v r g))
  (fun x=>w e s 2 4 7 5 8 rfl l p r v x)))
  (fun u=>w e s 0 6 1 3 7 rfl c t n u g))))
  (fun q=>w e s 0 6 2 4 7 rfl c q l p g)))
  (fun o=>b e 3 6 (fun p=>b e 4 6 (fun q=>w e s 0 4 6 3 5 rfl f q p m d)
  (fun q=>b e 2 7 (fun r=>b e 3 7 (fun t=>w e s 0 2 7 3 5 rfl z r t m d)
  (fun t=>b e 1 6 (fun u=>b e 2 6 (fun v=>w e s 0 2 6 1 4 rfl z v u h f)
  (fun v=>b e 1 8 (fun x=>b e 5 8 (fun y=>w e s 0 4 1 8 5 rfl f h x y d)
  (fun y=>b e 4 8 (fun A=>w e s 0 4 8 1 5 rfl f A x i d)
  (fun A=>w e s 2 5 8 4 6 rfl j y A q v)))
  (fun x=>b e 6 8 (fun y=>b e 3 8 (fun A=>w e s 1 5 3 8 6 rfl i m A y u)
  (fun A=>w e s 0 3 8 1 7 rfl a A x o g))
  (fun y=>w e s 0 3 1 8 6 rfl a n x y c))))
  (fun u=>w e s 0 3 7 1 6 rfl a t o u c)))
  (fun r=>w e s 0 6 4 2 7 rfl c q l r g)))
  (fun p=>w e s 0 6 3 1 7 rfl c p n o g))))
  (fun m=>b e 2 7 (fun n=>b e 2 6 (fun o=>b e 1 7 (fun p=>w e s 0 2 7 1 4 rfl z n p h f)
  (fun p=>b e 1 6 (fun q=>w e s 0 2 6 1 4 rfl z o q h f)
  (fun q=>b e 3 7 (fun r=>b e 1 8 (fun t=>b e 4 8 (fun u=>w e s 0 4 8 1 5 rfl f u t i d)
  (fun u=>b e 3 8 (fun v=>b e 6 8 (fun x=>w e s 2 6 8 3 7 rfl o x v r n)
  (fun x=>b e 4 7 (fun y=>w e s 1 4 7 3 8 rfl h y r v t)
  (fun y=>w e s 0 6 8 4 7 rfl c x u y g)))
  (fun v=>w e s 2 4 8 3 5 rfl l u v m j)))
  (fun t=>b e 6 8 (fun u=>b e 3 8 (fun v=>w e s 2 6 8 3 7 rfl o u v r n)
  (fun v=>w e s 0 3 8 1 6 rfl a v t q c))
  (fun u=>w e s 0 6 8 1 7 rfl c u t p g)))
  (fun r=>w e s 0 3 7 1 6 rfl a r p q c))))
  (fun o=>w e s 0 3 5 2 6 rfl a m j o c))
  (fun n=>w e s 0 3 5 2 7 rfl a m j n g)))))
  (fun i=>b e 3 5 (fun j=>b e 1 3 (fun l=>w e s 0 4 1 3 5 rfl f h l j d)
  (fun l=>b e 5 7 (fun m=>b e 1 7 (fun n=>w e s 0 4 1 7 5 rfl f h n m d)
  (fun n=>b e 3 6 (fun o=>b e 4 6 (fun p=>w e s 0 4 6 3 5 rfl f p o j d)
  (fun p=>b e 2 6 (fun q=>w e s 0 2 6 3 5 rfl z q o j d)
  (fun q=>b e 4 7 (fun r=>b e 3 7 (fun t=>w e s 0 4 7 3 5 rfl f r t j d)
  (fun t=>b e 2 5 (fun u=>w e s 0 2 5 7 4 rfl z u m r f)
  (fun u=>b e 2 4 (fun v=>w e s 0 2 4 7 5 rfl z v r m d)
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 0 4 8 3 5 rfl f y x j d)
  (fun y=>b e 5 8 (fun A=>b e 1 8 (fun B=>w e s 0 4 1 8 5 rfl f h B A d)
  (fun B=>w e s 1 5 2 4 8 rfl i u v y B))
  (fun A=>w e s 2 5 8 4 6 rfl u A y p q)))
  (fun x=>b e 5 8 (fun y=>b e 1 8 (fun A=>w e s 0 4 1 8 5 rfl f h A y d)
  (fun A=>w e s 0 3 8 1 7 rfl a x A n g))
  (fun y=>w e s 1 5 8 3 7 rfl i y x t n))))))
  (fun r=>b e 2 4 (fun t=>b e 2 7 (fun u=>w e s 0 4 2 7 5 rfl f t u m d)
  (fun u=>b e 3 7 (fun v=>b e 2 8 (fun x=>b e 3 8 (fun y=>w e s 0 2 8 3 5 rfl z x y j d)
  (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 4 rfl z x A h f)
  (fun A=>w e s 0 3 8 1 7 rfl a y A n g)))
  (fun x=>b e 6 8 (fun y=>b e 5 8 (fun A=>w e s 3 6 8 5 7 rfl o y A m v)
  (fun A=>w e s 1 5 8 2 7 rfl i A x u n))
  (fun y=>w e s 0 6 8 2 7 rfl c y x u g)))
  (fun v=>w e s 0 3 7 2 6 rfl a v u q c)))
  (fun t=>w e s 0 6 2 4 7 rfl c q t r g)))))
  (fun o=>w e s 0 6 3 1 7 rfl c o l n g)))
  (fun m=>w e s 0 3 1 5 7 rfl a l i m g)))
  (fun j=>b e 1 7 (fun l=>b e 5 7 (fun m=>w e s 0 4 1 7 5 rfl f h l m d)
  (fun m=>b e 3 6 (fun n=>b e 1 6 (fun o=>b e 2 7 (fun p=>w e s 0 2 7 1 4 rfl z p l h f)
  (fun p=>b e 2 5 (fun q=>b e 2 6 (fun r=>w e s 0 2 6 1 4 rfl z r o h f)
  (fun r=>b e 3 7 (fun t=>b e 4 7 (fun u=>w e s 1 4 7 3 6 rfl h u t n o)
  (fun u=>b e 4 6 (fun v=>w e s 1 4 6 3 7 rfl h v n t l)
  (fun v=>b e 4 8 (fun x=>b e 3 8 (fun y=>w e s 1 4 8 3 6 rfl h x y n o)
  (fun y=>b e 2 8 (fun A=>w e s 0 4 8 2 5 rfl f x A q d)
  (fun A=>w e s 0 3 8 2 6 rfl a y A r c)))
  (fun x=>b e 3 8 (fun y=>b e 6 8 (fun A=>w e s 1 6 8 3 7 rfl o A y t l)
  (fun A=>w e s 0 6 8 4 7 rfl c A x u g))
  (fun y=>w e s 0 3 8 4 6 rfl a y x v c)))))
  (fun t=>w e s 0 3 7 2 6 rfl a t p r c)))
  (fun q=>w e s 0 3 5 2 7 rfl a j q p g)))
  (fun o=>w e s 0 3 5 1 6 rfl a j i o c))
  (fun n=>w e s 0 6 3 5 7 rfl c n j m g)))
  (fun l=>w e s 0 3 5 1 7 rfl a j i l g))))
  (fun h=>b e 4 7 (fun i=>b e 1 7 (fun j=>b e 1 5 (fun l=>w e s 0 4 7 1 5 rfl f i j l d)
  (fun l=>b e 3 5 (fun m=>b e 3 7 (fun n=>w e s 0 4 7 3 5 rfl f i n m d)
  (fun n=>b e 5 7 (fun o=>b e 2 5 (fun p=>w e s 0 2 5 7 4 rfl z p o i f)
  (fun p=>b e 2 4 (fun q=>w e s 0 2 4 7 5 rfl z q i o d)
  (fun q=>b e 3 8 (fun r=>b e 4 8 (fun t=>w e s 0 4 8 3 5 rfl f t r m d)
  (fun t=>b e 1 8 (fun u=>w e s 1 7 5 3 8 rfl j o m r u)
  (fun u=>w e s 1 5 2 4 8 rfl l p q t u)))
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>b e 5 8 (fun v=>w e s 0 4 6 8 5 rfl f u t v d)
  (fun v=>b e 2 8 (fun x=>w e s 0 2 8 6 4 rfl z x t u f)
  (fun x=>w e s 1 4 2 8 5 rfl h q x v l)))
  (fun u=>b e 1 6 (fun v=>b e 4 8 (fun x=>w e s 1 6 8 4 7 rfl v t x i j)
  (fun x=>w e s 0 3 8 4 6 rfl a r x u c))
  (fun v=>w e s 1 5 2 4 6 rfl l p q u v)))
  (fun t=>w e s 0 6 8 3 7 rfl c t r n g)))))
  (fun o=>b e 1 6 (fun p=>b e 2 6 (fun q=>b e 2 4 (fun r=>w e s 1 6 2 4 7 rfl p q r i j)
  (fun r=>b e 2 7 (fun t=>b e 2 5 (fun u=>w e s 0 4 7 2 5 rfl f i t u d)
  (fun u=>b e 6 8 (fun v=>b e 4 8 (fun x=>w e s 0 2 6 8 4 rfl z q v x f)
  (fun x=>b e 1 8 (fun y=>w e s 1 7 2 6 8 rfl j t q v y)
  (fun y=>w e s 1 5 2 4 8 rfl l u r x y)))
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 0 4 8 3 5 rfl f y x m d)
  (fun y=>b e 2 8 (fun A=>w e s 0 2 8 3 5 rfl z A x m d)
  (fun A=>w e s 1 4 8 2 5 rfl h y A u l)))
  (fun x=>w e s 0 6 8 3 7 rfl c v x n g))))
  (fun t=>w e s 1 4 2 7 5 rfl h r t o l)))
  (fun q=>b e 2 5 (fun r=>b e 2 7 (fun t=>w e s 0 4 7 2 5 rfl f i t r d)
  (fun t=>w e s 0 3 7 2 6 rfl a n t q c))
  (fun r=>w e s 0 6 2 5 7 rfl c q r o g)))
  (fun p=>w e s 0 6 1 5 7 rfl c p l o g))))
  (fun m=>b e 1 6 (fun n=>b e 6 8 (fun o=>b e 4 8 (fun p=>w e s 1 6 8 4 7 rfl n o p i j)
  (fun p=>b e 3 8 (fun q=>b e 3 7 (fun r=>w e s 1 6 8 3 7 rfl n o q r j)
  (fun r=>b e 2 5 (fun t=>b e 2 7 (fun u=>w e s 0 4 7 2 5 rfl f i u t d)
  (fun u=>b e 2 6 (fun v=>b e 5 7 (fun x=>w e s 0 2 5 7 4 rfl z t x i f)
  (fun x=>b e 2 4 (fun y=>w e s 1 6 2 4 7 rfl n v y i j)
  (fun y=>w e s 1 4 2 7 5 rfl h y u x l)))
  (fun v=>w e s 0 3 7 2 6 rfl a r u v c)))
  (fun t=>b e 2 8 (fun u=>b e 2 7 (fun v=>w e s 1 6 8 2 7 rfl n o u v j)
  (fun v=>w e s 0 3 5 2 7 rfl a m t v g))
  (fun u=>w e s 1 4 8 2 5 rfl h p u t l))))
  (fun q=>w e s 1 4 8 3 5 rfl h p q m l)))
  (fun o=>b e 5 8 (fun p=>b e 2 5 (fun q=>b e 2 7 (fun r=>w e s 0 4 7 2 5 rfl f i r q d)
  (fun r=>b e 2 8 (fun t=>b e 2 4 (fun u=>w e s 0 4 2 8 5 rfl f u t p d)
  (fun u=>b e 5 7 (fun v=>w e s 0 2 5 7 4 rfl z q v i f)
  (fun v=>w e s 1 4 2 7 5 rfl h u r v l)))
  (fun t=>w e s 0 6 8 2 7 rfl c o t r g)))
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>b e 2 4 (fun u=>w e s 1 6 2 4 7 rfl n t u i j)
  (fun u=>b e 1 3 (fun v=>b e 3 7 (fun x=>w e s 1 3 7 2 6 rfl v x r t n)
  (fun x=>b e 3 6 (fun y=>w e s 1 3 6 2 7 rfl v y t r j)
  (fun y=>b e 2 8 (fun A=>b e 3 8 (fun B=>w e s 1 3 8 2 6 rfl v B A t n)
  (fun B=>w e s 0 6 8 3 7 rfl c o B x g))
  (fun A=>w e s 2 5 3 6 8 rfl q m y o A))))
  (fun v=>w e s 1 3 5 2 4 rfl v m q u h)))
  (fun t=>w e s 0 3 5 2 6 rfl a m q t c))
  (fun r=>w e s 0 3 5 2 7 rfl a m q r g)))
  (fun p=>w e s 0 3 5 8 6 rfl a m p o c)))
  (fun n=>w e s 0 3 5 1 6 rfl a m l n c))))
  (fun j=>b e 4 6 (fun l=>b e 5 7 (fun m=>b e 2 5 (fun n=>w e s 0 2 5 7 4 rfl z n m i f)
  (fun n=>b e 2 4 (fun o=>w e s 0 2 4 7 5 rfl z o i m d)
  (fun o=>b e 3 5 (fun p=>b e 3 6 (fun q=>w e s 0 4 6 3 5 rfl f l q p d)
  (fun q=>b e 3 7 (fun r=>w e s 0 4 7 3 5 rfl f i r p d)
  (fun r=>b e 1 6 (fun t=>b e 1 5 (fun u=>w e s 0 4 6 1 5 rfl f l t u d)
  (fun u=>b e 3 8 (fun v=>b e 4 8 (fun x=>w e s 0 4 8 3 5 rfl f x v p d)
  (fun x=>b e 2 8 (fun y=>w e s 0 2 8 3 5 rfl z y v p d)
  (fun y=>w e s 1 4 8 2 5 rfl h x y n u)))
  (fun v=>b e 5 8 (fun x=>b e 6 8 (fun y=>w e s 0 4 6 8 5 rfl f l y x d)
  (fun y=>w e s 0 6 8 3 7 rfl c y v r g))
  (fun x=>w e s 1 5 8 3 7 rfl u x v r j))))
  (fun t=>w e s 0 3 6 1 7 rfl a q t j g))))
  (fun p=>b e 2 7 (fun q=>b e 2 6 (fun r=>b e 1 5 (fun t=>b e 1 6 (fun u=>w e s 0 2 6 1 5 rfl z r u t d)
  (fun u=>b e 3 7 (fun v=>b e 6 8 (fun x=>b e 3 8 (fun y=>w e s 2 6 8 3 7 rfl r x y v q)
  (fun y=>b e 4 8 (fun A=>w e s 0 2 6 8 4 rfl z r x A f)
  (fun A=>w e s 2 4 8 3 5 rfl o A y p n)))
  (fun x=>b e 2 8 (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 5 rfl z y A t d)
  (fun A=>w e s 0 6 8 1 7 rfl c x A j g))
  (fun y=>w e s 1 4 2 8 6 rfl h o y x u)))
  (fun v=>w e s 0 3 7 1 6 rfl a v j u c)))
  (fun t=>w e s 0 3 5 1 7 rfl a p t j g))
  (fun r=>w e s 0 3 5 2 6 rfl a p n r c))
  (fun q=>w e s 0 3 5 2 7 rfl a p n q g)))))
  (fun m=>b e 3 5 (fun n=>b e 3 7 (fun o=>w e s 0 4 7 3 5 rfl f i o n d)
  (fun o=>b e 3 6 (fun p=>w e s 0 4 6 3 5 rfl f l p n d)
  (fun p=>b e 1 6 (fun q=>b e 1 5 (fun r=>w e s 0 4 6 1 5 rfl f l q r d)
  (fun r=>b e 3 8 (fun t=>b e 4 8 (fun u=>w e s 0 4 8 3 5 rfl f u t n d)
  (fun u=>b e 5 8 (fun v=>b e 6 8 (fun x=>w e s 0 4 6 8 5 rfl f l x v d)
  (fun x=>b e 2 8 (fun y=>w e s 0 2 8 3 5 rfl z y t n d)
  (fun y=>b e 2 7 (fun A=>b e 2 5 (fun B=>w e s 0 4 7 2 5 rfl f i A B d)
  (fun B=>w e s 1 4 8 2 5 rfl h u y B r))
  (fun A=>w e s 0 6 8 2 7 rfl c x y A g))))
  (fun v=>w e s 1 4 8 5 7 rfl h u v m j)))
  (fun t=>b e 5 8 (fun u=>b e 6 8 (fun v=>w e s 0 4 6 8 5 rfl f l v u d)
  (fun v=>w e s 0 6 8 3 7 rfl c v t o g))
  (fun u=>w e s 0 3 8 5 7 rfl a t u m g))))
  (fun q=>w e s 0 3 6 1 7 rfl a p q j g))))
  (fun n=>b e 3 6 (fun o=>b e 1 5 (fun p=>b e 1 6 (fun q=>w e s 0 4 6 1 5 rfl f l q p d)
  (fun q=>b e 3 7 (fun r=>b e 6 8 (fun t=>b e 3 8 (fun u=>w e s 3 7 4 6 8 rfl r i l t u)
  (fun u=>b e 5 8 (fun v=>w e s 0 4 6 8 5 rfl f l t v d)
  (fun v=>w e s 0 3 8 5 7 rfl a u v m g)))
  (fun t=>b e 1 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 1 5 rfl z v u p d)
  (fun v=>b e 2 7 (fun x=>b e 2 4 (fun y=>w e s 2 4 6 3 7 rfl y l o r x)
  (fun y=>w e s 1 4 2 8 6 rfl h y v t q))
  (fun x=>w e s 0 6 8 2 7 rfl c t v x g)))
  (fun u=>w e s 0 6 8 1 7 rfl c t u j g)))
  (fun r=>w e s 0 3 7 1 6 rfl a r j q c)))
  (fun p=>w e s 0 3 5 1 7 rfl a n p j g))
  (fun o=>w e s 0 6 3 5 7 rfl c o n m g))))
  (fun l=>w e s 0 6 4 1 7 rfl c l h j g)))
  (fun i=>b e 1 6 (fun j=>b e 1 3 (fun l=>b e 2 6 (fun m=>b e 1 5 (fun n=>w e s 0 2 6 1 5 rfl z m j n d)
  (fun n=>b e 3 5 (fun o=>b e 2 5 (fun p=>w e s 1 3 5 2 6 rfl l o p m j)
  (fun p=>b e 2 7 (fun q=>b e 3 7 (fun r=>w e s 0 2 7 3 5 rfl z q r o d)
  (fun r=>b e 3 8 (fun t=>b e 4 8 (fun u=>w e s 0 4 8 3 5 rfl f u t o d)
  (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 5 rfl z v t o d)
  (fun v=>w e s 1 4 8 2 5 rfl h u v p n)))
  (fun t=>b e 1 8 (fun u=>b e 6 8 (fun v=>b e 1 7 (fun x=>w e s 1 7 2 6 8 rfl x q m v u)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 6 8 5 rfl z m v y d)
  (fun y=>w e s 1 5 8 3 7 rfl n y t r x)))
  (fun v=>w e s 0 6 8 3 7 rfl c v t r g))
  (fun u=>w e s 1 4 7 3 8 rfl h i r t u))))
  (fun q=>w e s 1 4 7 2 5 rfl h i q p n)))
  (fun o=>b e 3 7 (fun p=>b e 2 7 (fun q=>w e s 1 3 7 2 6 rfl l p q m j)
  (fun q=>b e 2 5 (fun r=>b e 4 6 (fun t=>w e s 0 4 6 2 5 rfl f t m r d)
  (fun t=>b e 3 6 (fun u=>b e 2 4 (fun v=>b e 1 7 (fun x=>b e 4 8 (fun y=>b e 3 8 (fun A=>w e s 2 4 8 3 6 rfl v y A u m)
  (fun A=>b e 2 8 (fun B=>w e s 0 4 8 2 5 rfl f y B r d)
  (fun B=>w e s 0 3 8 2 7 rfl a A B q g)))
  (fun y=>b e 3 8 (fun A=>b e 5 8 (fun B=>w e s 2 5 8 3 6 rfl r B A u m)
  (fun B=>b e 6 8 (fun C=>w e s 1 6 8 3 7 rfl j C A p x)
  (fun C=>w e s 0 3 5 8 6 rfl a o B C c)))
  (fun A=>w e s 0 3 8 4 6 rfl a A y t c)))
  (fun x=>w e s 0 3 5 1 7 rfl a o n x g))
  (fun v=>w e s 0 6 4 2 7 rfl c t v q g))
  (fun u=>w e s 0 3 6 4 7 rfl a u t i g)))
  (fun r=>w e s 0 3 5 2 7 rfl a o r q g)))
  (fun p=>w e s 1 4 7 3 5 rfl h i p o n))))
  (fun m=>b e 2 4 (fun n=>b e 4 6 (fun o=>b e 1 5 (fun p=>w e s 0 4 6 1 5 rfl f o j p d)
  (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>w e s 1 6 4 2 7 rfl j o n q r)
  (fun r=>b e 5 7 (fun t=>w e s 0 4 2 7 5 rfl f n q t d)
  (fun t=>b e 3 5 (fun u=>b e 3 7 (fun v=>w e s 0 2 7 3 5 rfl z q v u d)
  (fun v=>b e 3 8 (fun x=>b e 4 8 (fun y=>w e s 0 4 8 3 5 rfl f y x u d)
  (fun y=>b e 6 8 (fun A=>b e 5 8 (fun B=>w e s 0 4 6 8 5 rfl f o A B d)
  (fun B=>w e s 1 4 8 5 7 rfl h y B t r))
  (fun A=>w e s 0 6 8 4 7 rfl c A y i g)))
  (fun x=>b e 5 8 (fun y=>b e 6 8 (fun A=>w e s 0 4 6 8 5 rfl f o A y d)
  (fun A=>w e s 0 6 8 3 7 rfl c A x v g))
  (fun y=>w e s 0 3 8 5 7 rfl a x y t g))))
  (fun u=>w e s 0 3 5 1 7 rfl a u p r g))))
  (fun q=>b e 2 5 (fun r=>b e 3 7 (fun t=>b e 3 6 (fun u=>b e 3 5 (fun v=>w e s 0 4 6 3 5 rfl f o u v d)
  (fun v=>b e 1 7 (fun x=>b e 2 8 (fun y=>b e 3 8 (fun A=>w e s 2 4 6 3 8 rfl n o u A y)
  (fun A=>b e 4 8 (fun B=>w e s 0 4 8 2 5 rfl f B y r d)
  (fun B=>w e s 0 3 8 4 7 rfl a A B i g)))
  (fun y=>b e 1 8 (fun A=>b e 6 8 (fun B=>w e s 1 7 3 6 8 rfl x t u B A)
  (fun B=>w e s 0 6 8 2 7 rfl c B y q g))
  (fun A=>w e s 1 4 7 2 8 rfl h i q y A)))
  (fun x=>w e s 0 3 5 1 7 rfl a v p x g)))
  (fun u=>w e s 0 3 6 2 7 rfl a u m q g))
  (fun t=>w e s 0 3 7 2 6 rfl a t q m c))
  (fun r=>w e s 1 4 7 2 5 rfl h i q r p))))
  (fun o=>b e 1 7 (fun p=>b e 3 7 (fun q=>b e 3 6 (fun r=>b e 5 8 (fun t=>b e 2 8 (fun u=>w e s 0 4 2 8 5 rfl f n u t d)
  (fun u=>b e 1 8 (fun v=>b e 6 8 (fun x=>w e s 1 7 3 6 8 rfl p q r x v)
  (fun x=>b e 2 7 (fun y=>b e 3 5 (fun A=>w e s 0 2 7 3 5 rfl z y q A d)
  (fun A=>b e 2 5 (fun B=>w e s 1 7 2 5 8 rfl p y B t v)
  (fun B=>w e s 0 3 5 2 6 rfl a A B m c)))
  (fun y=>w e s 0 6 8 2 7 rfl c x u y g)))
  (fun v=>w e s 1 4 6 2 8 rfl h o m u v)))
  (fun t=>b e 6 8 (fun u=>b e 3 8 (fun v=>w e s 1 6 8 3 7 rfl j u v q p)
  (fun v=>b e 5 7 (fun x=>b e 3 5 (fun y=>w e s 1 6 3 5 7 rfl j r y x p)
  (fun y=>b e 4 8 (fun A=>b e 2 8 (fun B=>b e 2 5 (fun C=>w e s 0 4 8 2 5 rfl f A B C d)
  (fun C=>w e s 0 3 5 2 6 rfl a y C m c))
  (fun B=>w e s 0 3 8 2 6 rfl a v B m c))
  (fun A=>w e s 0 3 8 4 6 rfl a v A o c)))
  (fun x=>w e s 0 3 8 5 7 rfl a v t x g)))
  (fun u=>b e 5 7 (fun v=>b e 3 5 (fun x=>w e s 1 6 3 5 7 rfl j r x v p)
  (fun x=>w e s 0 3 5 8 6 rfl a x t u c))
  (fun v=>w e s 0 6 8 5 7 rfl c u t v g))))
  (fun r=>w e s 0 3 6 4 7 rfl a r o i g))
  (fun q=>w e s 0 3 7 4 6 rfl a q i o c))
  (fun p=>w e s 0 6 4 1 7 rfl c o h p g)))
  (fun n=>w e s 0 6 2 4 7 rfl c m n i g)))
  (fun l=>w e s 0 3 1 4 7 rfl a l h i g))
  (fun j=>w e s 0 6 1 4 7 rfl c j h i g)))))
  (fun f=>b e 0 7 (fun g=>b e 4 7 (fun h=>b e 4 8 (fun i=>b e 5 8 (fun j=>w e s 0 5 8 4 7 rfl d j i h g)
  (fun j=>b e 2 8 (fun l=>w e s 0 2 8 4 7 rfl z l i h g)
  (fun l=>b e 2 4 (fun m=>b e 2 5 (fun n=>w e s 0 5 2 4 7 rfl d n m h g)
  (fun n=>b e 5 7 (fun o=>w e s 0 2 4 7 5 rfl z m h o d)
  (fun o=>b e 2 6 (fun p=>b e 4 6 (fun q=>w e s 0 2 6 4 7 rfl z p q h g)
  (fun q=>b e 1 7 (fun r=>b e 1 6 (fun t=>w e s 0 2 6 1 7 rfl z p t r g)
  (fun t=>b e 1 3 (fun u=>b e 3 8 (fun v=>w e s 1 3 8 4 7 rfl u v i h r)
  (fun v=>b e 3 7 (fun x=>b e 3 6 (fun y=>w e s 0 2 6 3 7 rfl z p y x g)
  (fun y=>b e 1 5 (fun A=>w e s 0 5 1 3 7 rfl d A u x g)
  (fun A=>w e s 1 5 8 3 6 rfl A j v y t)))
  (fun x=>w e s 2 5 7 3 8 rfl n o x v l)))
  (fun u=>w e s 0 3 1 6 4 rfl a u t q f)))
  (fun r=>b e 1 8 (fun t=>b e 1 6 (fun u=>w e s 1 6 2 4 8 rfl u p m i t)
  (fun u=>b e 6 8 (fun v=>b e 2 7 (fun x=>w e s 2 6 8 4 7 rfl p v i h x)
  (fun x=>b e 1 5 (fun y=>b e 1 4 (fun A=>w e s 0 2 4 1 5 rfl z m A y d)
  (fun A=>b e 3 7 (fun B=>b e 3 6 (fun C=>w e s 0 2 6 3 7 rfl z p C B g)
  (fun C=>w e s 0 3 6 1 4 rfl a C u A f))
  (fun B=>w e s 0 3 7 1 4 rfl a B r A f)))
  (fun y=>w e s 1 5 8 2 7 rfl y j l x r)))
  (fun v=>w e s 1 6 8 5 7 rfl u v j o r)))
  (fun t=>w e s 1 7 5 2 8 rfl r o n l t))))
  (fun p=>b e 3 8 (fun q=>b e 3 5 (fun r=>b e 3 7 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 3 5 rfl z u t r d)
  (fun u=>b e 6 8 (fun v=>b e 4 6 (fun x=>w e s 3 7 4 6 8 rfl t h x v q)
  (fun x=>b e 3 6 (fun y=>w e s 3 6 8 4 7 rfl y v i h t)
  (fun y=>b e 1 4 (fun A=>b e 1 7 (fun B=>w e s 0 2 4 1 7 rfl z m A B g)
  (fun B=>b e 1 8 (fun C=>w e s 1 4 7 3 8 rfl A h t q C)
  (fun C=>w e s 1 7 2 5 8 rfl B u n j C)))
  (fun A=>b e 1 7 (fun B=>b e 1 6 (fun C=>w e s 1 6 8 3 7 rfl C v q t B)
  (fun C=>w e s 0 3 6 1 4 rfl a y C A f))
  (fun B=>w e s 1 4 6 2 7 rfl A x p u B)))))
  (fun v=>w e s 2 6 8 5 7 rfl p v j o u)))
  (fun t=>b e 3 6 (fun u=>b e 2 7 (fun v=>b e 1 7 (fun x=>b e 1 8 (fun y=>w e s 1 7 2 4 8 rfl x v m i y)
  (fun y=>b e 1 6 (fun A=>b e 6 8 (fun B=>w e s 1 6 8 4 7 rfl A B i h x)
  (fun B=>b e 1 5 (fun C=>w e s 0 2 7 1 5 rfl z v x C d)
  (fun C=>w e s 1 5 2 6 8 rfl C n p B y)))
  (fun A=>w e s 1 6 2 5 8 rfl A p n j y)))
  (fun x=>b e 1 6 (fun y=>b e 1 4 (fun A=>w e s 1 4 8 3 6 rfl A i q u y)
  (fun A=>w e s 0 3 7 1 4 rfl a t x A f))
  (fun y=>w e s 0 3 7 1 6 rfl a t x y c)))
  (fun v=>w e s 0 3 7 2 6 rfl a t v p c))
  (fun u=>w e s 2 5 7 3 6 rfl n o t u p)))
  (fun r=>w e s 0 3 5 2 6 rfl a r n p c))
  (fun q=>w e s 0 3 8 2 6 rfl a q l p c)))))
  (fun m=>b e 6 8 (fun n=>b e 3 8 (fun o=>b e 3 7 (fun p=>b e 4 6 (fun q=>w e s 3 7 4 6 8 rfl p h q n o)
  (fun q=>b e 3 6 (fun r=>w e s 3 6 8 4 7 rfl r n i h p)
  (fun r=>b e 2 6 (fun t=>b e 2 7 (fun u=>w e s 2 6 8 3 7 rfl t n o p u)
  (fun u=>b e 1 5 (fun v=>b e 1 4 (fun x=>w e s 0 5 1 4 7 rfl d v x h g)
  (fun x=>b e 1 3 (fun y=>w e s 0 5 1 3 7 rfl d v y p g)
  (fun y=>w e s 0 3 1 4 6 rfl a y x q c)))
  (fun v=>b e 1 7 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 7 rfl z t y x g)
  (fun y=>b e 2 5 (fun A=>b e 3 5 (fun B=>w e s 0 2 5 3 7 rfl z A B p g)
  (fun B=>w e s 0 3 5 1 6 rfl a B v y c))
  (fun A=>w e s 1 5 2 4 6 rfl v A m q y)))
  (fun x=>w e s 1 5 8 2 7 rfl v j l u x))))
  (fun t=>w e s 0 3 6 2 4 rfl a r t m f))))
  (fun p=>b e 2 7 (fun q=>b e 2 6 (fun r=>w e s 2 6 8 4 7 rfl r n i h q)
  (fun r=>b e 3 6 (fun t=>b e 1 4 (fun u=>b e 1 6 (fun v=>w e s 1 4 8 3 6 rfl u i o t v)
  (fun v=>b e 1 5 (fun x=>w e s 0 5 1 4 7 rfl d x u h g)
  (fun x=>w e s 1 5 8 2 6 rfl x j l r v)))
  (fun u=>b e 1 5 (fun v=>b e 1 7 (fun x=>w e s 0 2 7 1 5 rfl z q x v d)
  (fun x=>w e s 0 3 7 1 4 rfl a p x u f))
  (fun v=>w e s 1 4 2 8 5 rfl u m l j v)))
  (fun t=>w e s 0 3 6 2 4 rfl a t r m f)))
  (fun q=>w e s 0 3 7 2 4 rfl a p q m f)))
  (fun o=>w e s 0 3 8 2 4 rfl a o l m f))
  (fun n=>w e s 0 4 2 8 6 rfl f m l n c)))))
  (fun i=>b e 1 4 (fun j=>b e 1 5 (fun l=>w e s 0 5 1 4 7 rfl d l j h g)
  (fun l=>b e 2 4 (fun m=>b e 2 5 (fun n=>w e s 0 5 2 4 7 rfl d n m h g)
  (fun n=>b e 5 7 (fun o=>w e s 0 2 4 7 5 rfl z m h o d)
  (fun o=>b e 1 7 (fun p=>w e s 0 2 4 1 7 rfl z m j p g)
  (fun p=>b e 2 6 (fun q=>b e 4 6 (fun r=>w e s 0 2 6 4 7 rfl z q r h g)
  (fun r=>b e 3 8 (fun t=>b e 3 7 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 7 rfl z v t u g)
  (fun v=>b e 1 8 (fun x=>w e s 1 4 7 3 8 rfl j h u t x)
  (fun x=>w e s 1 7 5 2 8 rfl p o n v x)))
  (fun u=>b e 1 6 (fun v=>b e 2 7 (fun x=>w e s 1 4 7 2 6 rfl j h x q v)
  (fun x=>b e 1 3 (fun y=>b e 2 8 (fun A=>w e s 1 3 8 2 4 rfl y t A m j)
  (fun A=>b e 5 8 (fun B=>b e 6 8 (fun C=>w e s 0 2 6 8 5 rfl z q C B d)
  (fun C=>b e 3 6 (fun D=>w e s 1 3 6 2 4 rfl y D q m j)
  (fun D=>w e s 0 3 6 8 4 rfl a D C i f)))
  (fun B=>w e s 1 5 8 2 7 rfl l B A x p)))
  (fun y=>w e s 1 3 7 2 5 rfl y u x n l)))
  (fun v=>w e s 0 3 7 1 6 rfl a u p v c)))
  (fun t=>w e s 0 3 8 4 6 rfl a t i r c)))
  (fun q=>b e 1 6 (fun r=>b e 2 8 (fun t=>b e 6 8 (fun u=>w e s 1 4 2 8 6 rfl j m t u r)
  (fun u=>b e 1 8 (fun v=>b e 4 6 (fun x=>w e s 1 6 4 2 8 rfl r x m t v)
  (fun x=>b e 5 8 (fun y=>b e 2 7 (fun A=>w e s 0 5 8 2 7 rfl d y t A g)
  (fun A=>b e 3 8 (fun B=>b e 3 7 (fun C=>w e s 0 2 8 3 7 rfl z t B C g)
  (fun C=>w e s 0 3 7 2 6 rfl a C A q c))
  (fun B=>w e s 0 3 8 4 6 rfl a B i x c)))
  (fun y=>w e s 2 5 8 4 6 rfl n y i x q)))
  (fun v=>w e s 1 5 2 6 8 rfl l n q u v)))
  (fun t=>w e s 0 4 8 2 6 rfl f i t q c))
  (fun r=>w e s 1 6 2 5 7 rfl r q n o p))))))
  (fun m=>b e 2 6 (fun n=>b e 4 6 (fun o=>w e s 0 2 6 4 7 rfl z n o h g)
  (fun o=>b e 3 8 (fun p=>b e 1 6 (fun q=>b e 2 7 (fun r=>w e s 1 4 7 2 6 rfl j h r n q)
  (fun r=>b e 3 7 (fun t=>b e 1 8 (fun u=>w e s 1 4 7 3 8 rfl j h t p u)
  (fun u=>b e 1 7 (fun v=>w e s 0 2 6 1 7 rfl z n q v g)
  (fun v=>w e s 1 7 2 4 8 rfl v r m i u)))
  (fun t=>w e s 0 3 7 2 4 rfl a t r m f)))
  (fun q=>b e 5 8 (fun r=>b e 2 5 (fun t=>b e 3 6 (fun u=>w e s 2 5 8 3 6 rfl t r p u n)
  (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 5 rfl z n v r d)
  (fun v=>w e s 0 3 6 8 4 rfl a u v i f)))
  (fun t=>w e s 1 5 2 4 6 rfl l t m o q))
  (fun r=>w e s 1 5 8 4 6 rfl l r i o q)))
  (fun p=>w e s 0 3 8 4 6 rfl a p i o c)))
  (fun n=>b e 2 8 (fun o=>b e 3 6 (fun p=>b e 1 8 (fun q=>b e 2 7 (fun r=>w e s 1 4 7 2 8 rfl j h r o q)
  (fun r=>b e 3 7 (fun t=>b e 3 8 (fun u=>w e s 0 2 8 3 7 rfl z o u t g)
  (fun u=>b e 1 6 (fun v=>w e s 1 4 7 3 6 rfl j h t p v)
  (fun v=>b e 5 7 (fun x=>b e 4 6 (fun y=>b e 3 5 (fun A=>w e s 3 5 7 4 6 rfl A x h y p)
  (fun A=>w e s 0 3 5 1 6 rfl a A l v c))
  (fun y=>w e s 0 3 8 4 6 rfl a u i y c))
  (fun x=>w e s 1 5 7 2 6 rfl l x r n v))))
  (fun t=>w e s 0 3 7 2 4 rfl a t r m f)))
  (fun q=>b e 1 6 (fun r=>b e 3 7 (fun t=>w e s 1 4 7 3 6 rfl j h t p r)
  (fun t=>b e 2 7 (fun u=>b e 5 8 (fun v=>w e s 0 5 8 2 7 rfl d v o u g)
  (fun v=>b e 3 5 (fun x=>b e 1 3 (fun y=>b e 5 7 (fun A=>w e s 1 3 5 7 4 rfl y x A h j)
  (fun A=>b e 3 8 (fun B=>w e s 0 2 8 3 5 rfl z o B x d)
  (fun B=>w e s 1 5 7 3 8 rfl l A t B q)))
  (fun y=>w e s 0 3 1 8 4 rfl a y q i f))
  (fun x=>w e s 0 3 5 8 4 rfl a x v i f)))
  (fun u=>w e s 0 3 7 2 4 rfl a t u m f)))
  (fun r=>w e s 0 4 8 1 6 rfl f i q r c)))
  (fun p=>w e s 0 3 6 2 4 rfl a p n m f))
  (fun o=>w e s 0 4 8 2 6 rfl f i o n c)))))
  (fun j=>b e 3 8 (fun l=>b e 2 8 (fun m=>b e 3 7 (fun n=>w e s 0 2 8 3 7 rfl z m l n g)
  (fun n=>b e 1 7 (fun o=>b e 3 5 (fun p=>w e s 0 2 8 3 5 rfl z m l p d)
  (fun p=>b e 5 8 (fun q=>b e 2 7 (fun r=>w e s 0 5 8 2 7 rfl d q m r g)
  (fun r=>b e 1 8 (fun t=>w e s 0 2 8 1 7 rfl z m t o g)
  (fun t=>b e 1 6 (fun u=>b e 2 6 (fun v=>w e s 0 2 6 1 7 rfl z v u o g)
  (fun v=>w e s 0 3 7 2 6 rfl a n r v c))
  (fun u=>w e s 0 4 8 1 6 rfl f i t u c))))
  (fun q=>w e s 0 3 5 8 4 rfl a p q i f)))
  (fun o=>w e s 0 3 7 1 4 rfl a n o j f)))
  (fun m=>b e 2 6 (fun n=>b e 4 6 (fun o=>w e s 0 2 6 4 7 rfl z n o h g)
  (fun o=>b e 1 3 (fun p=>b e 1 7 (fun q=>b e 3 5 (fun r=>w e s 0 5 3 1 7 rfl d r p q g)
  (fun r=>b e 5 8 (fun t=>b e 1 8 (fun u=>w e s 0 5 8 1 7 rfl d t u q g)
  (fun u=>b e 1 6 (fun v=>w e s 0 2 6 1 7 rfl z n v q g)
  (fun v=>w e s 0 4 8 1 6 rfl f i u v c)))
  (fun t=>w e s 0 3 5 8 4 rfl a r t i f)))
  (fun q=>b e 2 7 (fun r=>b e 3 7 (fun t=>b e 1 6 (fun u=>w e s 1 3 7 2 6 rfl p t r n u)
  (fun u=>b e 3 6 (fun v=>w e s 0 2 6 3 7 rfl z n v t g)
  (fun v=>w e s 0 3 6 1 4 rfl a v u j f)))
  (fun t=>w e s 0 3 7 1 4 rfl a t q j f))
  (fun r=>w e s 1 4 8 2 7 rfl j i m r q)))
  (fun p=>w e s 0 3 1 4 6 rfl a p j o c)))
  (fun n=>w e s 0 4 8 2 6 rfl f i m n c)))
  (fun l=>b e 3 6 (fun m=>b e 4 6 (fun n=>b e 1 8 (fun o=>b e 2 6 (fun p=>w e s 0 2 6 4 7 rfl z p n h g)
  (fun p=>b e 2 8 (fun q=>b e 1 7 (fun r=>w e s 0 2 8 1 7 rfl z q o r g)
  (fun r=>b e 3 7 (fun t=>b e 1 5 (fun u=>w e s 0 2 8 1 5 rfl z q o u d)
  (fun u=>b e 3 5 (fun v=>b e 5 7 (fun x=>w e s 3 5 7 4 6 rfl v x h n m)
  (fun x=>b e 5 8 (fun y=>b e 2 7 (fun A=>w e s 0 2 7 3 5 rfl z A t v d)
  (fun A=>b e 1 6 (fun B=>w e s 1 6 3 5 8 rfl B m v y o)
  (fun B=>w e s 1 5 7 2 6 rfl u x A p B)))
  (fun y=>w e s 1 4 8 5 7 rfl j i y x r)))
  (fun v=>w e s 0 3 5 1 4 rfl a v u j f)))
  (fun t=>w e s 0 3 7 1 4 rfl a t r j f)))
  (fun q=>w e s 0 3 8 2 6 rfl a l q p c)))
  (fun o=>w e s 0 3 8 1 4 rfl a l o j f))
  (fun n=>w e s 0 3 8 4 6 rfl a l i n c))
  (fun m=>w e s 0 4 8 3 6 rfl f i l m c)))))
  (fun h=>b e 3 7 (fun i=>b e 1 7 (fun j=>b e 3 5 (fun l=>b e 1 3 (fun m=>w e s 0 5 3 1 7 rfl d l m j g)
  (fun m=>b e 2 7 (fun n=>w e s 0 2 7 3 5 rfl z n i l d)
  (fun n=>b e 2 6 (fun o=>b e 3 6 (fun p=>w e s 0 2 6 3 5 rfl z o p l d)
  (fun p=>b e 1 4 (fun q=>b e 1 6 (fun r=>w e s 0 2 6 1 7 rfl z o r j g)
  (fun r=>b e 2 5 (fun t=>w e s 0 2 5 3 7 rfl z t l i g)
  (fun t=>b e 2 4 (fun u=>w e s 0 2 4 1 7 rfl z u q j g)
  (fun u=>b e 1 8 (fun v=>b e 5 8 (fun x=>w e s 0 5 8 1 7 rfl d x v j g)
  (fun x=>b e 4 8 (fun y=>b e 3 8 (fun A=>w e s 1 4 8 3 7 rfl q y A i j)
  (fun A=>b e 1 5 (fun B=>b e 2 8 (fun C=>w e s 0 2 8 1 5 rfl z C v B d)
  (fun C=>w e s 0 3 8 2 4 rfl a A C u f))
  (fun B=>w e s 1 5 8 3 6 rfl B x A p r)))
  (fun y=>w e s 2 5 8 4 7 rfl t x y h n)))
  (fun v=>b e 4 8 (fun x=>b e 3 8 (fun y=>w e s 1 4 8 3 7 rfl q x y i j)
  (fun y=>w e s 0 3 8 1 6 rfl a y v r c))
  (fun x=>w e s 0 3 1 8 4 rfl a m v x f))))))
  (fun q=>w e s 0 4 1 3 6 rfl f q m p c)))
  (fun o=>w e s 0 4 7 2 6 rfl f h n o c))))
  (fun l=>b e 5 7 (fun m=>b e 5 8 (fun n=>b e 3 8 (fun o=>w e s 0 5 8 3 7 rfl d n o i g)
  (fun o=>b e 1 8 (fun p=>w e s 0 5 8 1 7 rfl d n p j g)
  (fun p=>b e 1 6 (fun q=>b e 6 8 (fun r=>w e s 1 6 8 5 7 rfl q r n m j)
  (fun r=>b e 1 4 (fun t=>b e 4 8 (fun u=>w e s 1 4 8 5 7 rfl t u n m j)
  (fun u=>b e 3 6 (fun v=>b e 4 6 (fun x=>w e s 1 4 6 3 7 rfl t x v i j)
  (fun x=>w e s 0 3 8 4 6 rfl a o u x c))
  (fun v=>w e s 0 3 6 8 4 rfl a v r u f)))
  (fun t=>w e s 0 3 8 1 4 rfl a o p t f)))
  (fun q=>w e s 0 3 8 1 6 rfl a o p q c))))
  (fun n=>b e 6 8 (fun o=>b e 2 6 (fun p=>b e 3 6 (fun q=>w e s 0 2 6 3 7 rfl z p q i g)
  (fun q=>b e 1 6 (fun r=>w e s 0 2 6 1 7 rfl z p r j g)
  (fun r=>b e 1 4 (fun t=>b e 1 5 (fun u=>b e 2 5 (fun v=>w e s 0 2 5 1 7 rfl z v u j g)
  (fun v=>b e 2 4 (fun x=>w e s 0 2 4 1 5 rfl z x t u d)
  (fun x=>w e s 0 3 5 2 4 rfl a l v x f)))
  (fun u=>w e s 0 3 5 1 6 rfl a l u r c))
  (fun t=>w e s 0 3 6 1 4 rfl a q r t f))))
  (fun p=>b e 2 7 (fun q=>b e 2 5 (fun r=>b e 1 5 (fun t=>w e s 0 2 5 1 7 rfl z r t j g)
  (fun t=>b e 1 6 (fun u=>b e 3 8 (fun v=>w e s 1 6 8 3 7 rfl u o v i j)
  (fun v=>b e 2 8 (fun x=>w e s 1 6 8 2 7 rfl u o x q j)
  (fun x=>w e s 0 3 8 2 6 rfl a v x p c)))
  (fun u=>w e s 0 3 5 1 6 rfl a l t u c)))
  (fun r=>w e s 0 3 5 2 6 rfl a l r p c))
  (fun q=>w e s 0 4 7 2 6 rfl f h q p c)))
  (fun o=>w e s 0 3 5 8 6 rfl a l n o c)))
  (fun m=>w e s 0 3 5 7 4 rfl a l m h f)))
  (fun j=>b e 1 6 (fun l=>b e 1 3 (fun m=>b e 1 5 (fun n=>w e s 0 5 1 3 7 rfl d n m i g)
  (fun n=>b e 3 5 (fun o=>b e 2 7 (fun p=>w e s 0 2 7 3 5 rfl z p i o d)
  (fun p=>b e 2 6 (fun q=>b e 2 5 (fun r=>w e s 0 2 5 3 7 rfl z r o i g)
  (fun r=>b e 2 4 (fun t=>b e 1 4 (fun u=>b e 3 6 (fun v=>w e s 0 2 6 3 5 rfl z q v o d)
  (fun v=>b e 2 8 (fun x=>b e 4 8 (fun y=>w e s 1 4 8 2 6 rfl u y x q l)
  (fun y=>b e 5 8 (fun A=>b e 6 8 (fun B=>w e s 0 2 6 8 5 rfl z q B A d)
  (fun B=>w e s 0 3 6 8 4 rfl a v B y f))
  (fun A=>w e s 1 5 8 4 7 rfl n A y h j)))
  (fun x=>b e 5 8 (fun y=>b e 6 8 (fun A=>w e s 0 2 6 8 5 rfl z q A y d)
  (fun A=>b e 4 8 (fun B=>w e s 0 2 4 8 5 rfl z t B y d)
  (fun B=>w e s 0 3 6 8 4 rfl a v A B f)))
  (fun y=>w e s 1 5 8 2 7 rfl n y x p j))))
  (fun u=>w e s 1 4 7 2 5 rfl u h p r n))
  (fun t=>w e s 1 5 2 4 7 rfl n r t h j)))
  (fun q=>w e s 0 4 7 2 6 rfl f h p q c)))
  (fun o=>b e 5 7 (fun p=>b e 1 4 (fun q=>b e 2 6 (fun r=>b e 2 7 (fun t=>w e s 1 3 7 2 6 rfl m i t r l)
  (fun t=>b e 3 6 (fun u=>w e s 0 2 6 3 7 rfl z r u i g)
  (fun u=>b e 5 8 (fun v=>b e 1 8 (fun x=>w e s 1 3 7 5 8 rfl m i p v x)
  (fun x=>b e 6 8 (fun y=>w e s 0 2 6 8 5 rfl z r y v d)
  (fun y=>w e s 1 5 3 6 8 rfl n o u y x)))
  (fun v=>b e 4 8 (fun x=>b e 2 8 (fun y=>w e s 1 4 8 2 6 rfl q x y r l)
  (fun y=>w e s 1 5 8 2 7 rfl n v y t j))
  (fun x=>w e s 0 3 5 8 4 rfl a o v x f)))))
  (fun r=>b e 2 7 (fun t=>b e 2 4 (fun u=>w e s 1 3 7 2 4 rfl m i t u q)
  (fun u=>b e 3 6 (fun v=>b e 2 8 (fun x=>b e 6 8 (fun y=>w e s 2 7 3 6 8 rfl t i v y x)
  (fun y=>b e 5 8 (fun A=>w e s 0 2 8 5 7 rfl z x A p g)
  (fun A=>w e s 0 3 5 8 6 rfl a o A y c)))
  (fun x=>b e 1 8 (fun y=>b e 5 8 (fun A=>w e s 1 3 7 5 8 rfl m i p A y)
  (fun A=>b e 4 8 (fun B=>b e 3 8 (fun C=>w e s 1 4 8 3 6 rfl q B C v l)
  (fun C=>w e s 0 3 8 2 4 rfl a C x u f))
  (fun B=>w e s 0 3 5 8 4 rfl a o A B f)))
  (fun y=>w e s 1 7 4 2 8 rfl j h u x y)))
  (fun v=>w e s 0 3 6 2 4 rfl a v r u f)))
  (fun t=>w e s 0 4 7 2 6 rfl f h t r c)))
  (fun q=>w e s 0 3 5 1 4 rfl a o n q f))
  (fun p=>w e s 0 3 5 7 4 rfl a o p h f))))
  (fun m=>w e s 0 3 1 7 4 rfl a m j h f))
  (fun l=>w e s 0 4 7 1 6 rfl f h j l c)))
  (fun i=>b e 3 6 (fun j=>b e 4 6 (fun l=>b e 3 5 (fun m=>b e 2 6 (fun n=>w e s 0 2 6 3 5 rfl z n j m d)
  (fun n=>b e 2 7 (fun o=>b e 1 7 (fun p=>b e 1 3 (fun q=>w e s 0 5 3 1 7 rfl d m q p g)
  (fun q=>b e 1 5 (fun r=>w e s 0 2 7 1 5 rfl z o p r d)
  (fun r=>b e 1 8 (fun t=>b e 5 8 (fun u=>w e s 0 5 8 1 7 rfl d u t p g)
  (fun u=>b e 2 8 (fun v=>w e s 0 2 8 1 7 rfl z v t p g)
  (fun v=>b e 1 6 (fun x=>b e 2 4 (fun y=>w e s 1 6 4 2 7 rfl x l y o p)
  (fun y=>b e 5 7 (fun A=>w e s 1 6 3 5 7 rfl x j m A p)
  (fun A=>w e s 2 4 7 5 8 rfl y h A u v)))
  (fun x=>w e s 1 5 8 2 6 rfl r u v n x))))
  (fun t=>b e 4 8 (fun u=>b e 5 8 (fun v=>w e s 3 5 8 4 6 rfl m v u l j)
  (fun v=>b e 5 7 (fun x=>b e 1 6 (fun y=>w e s 1 6 3 5 7 rfl y j m x p)
  (fun y=>b e 2 8 (fun A=>b e 3 8 (fun B=>w e s 0 2 8 3 5 rfl z A B m d)
  (fun B=>w e s 0 3 8 1 6 rfl a B t y c))
  (fun A=>w e s 1 5 8 2 6 rfl r v A n y)))
  (fun x=>w e s 1 3 7 5 8 rfl q i x v t)))
  (fun u=>w e s 0 3 1 8 4 rfl a q t u f)))))
  (fun p=>b e 1 6 (fun q=>b e 1 4 (fun r=>b e 1 5 (fun t=>w e s 1 4 6 3 5 rfl r l j m t)
  (fun t=>b e 1 3 (fun u=>b e 2 8 (fun v=>b e 5 8 (fun x=>w e s 0 5 8 2 7 rfl d x v o g)
  (fun x=>b e 3 8 (fun y=>w e s 0 2 8 3 5 rfl z v y m d)
  (fun y=>w e s 1 5 8 3 7 rfl t x y i p)))
  (fun v=>b e 4 8 (fun x=>b e 3 8 (fun y=>w e s 1 3 8 4 6 rfl u y x l q)
  (fun y=>w e s 0 3 8 2 6 rfl a y v n c))
  (fun x=>w e s 0 4 8 2 6 rfl f x v n c)))
  (fun u=>w e s 0 3 1 7 4 rfl a u p h f)))
  (fun r=>w e s 0 3 7 1 4 rfl a i p r f))
  (fun q=>w e s 0 3 7 1 6 rfl a i p q c)))
  (fun o=>w e s 0 3 7 2 6 rfl a i o n c)))
  (fun m=>b e 5 7 (fun n=>b e 1 7 (fun o=>b e 5 8 (fun p=>b e 1 8 (fun q=>w e s 0 5 8 1 7 rfl d p q o g)
  (fun q=>b e 2 8 (fun r=>w e s 0 2 8 5 7 rfl z r p n g)
  (fun r=>b e 2 6 (fun t=>b e 6 8 (fun u=>w e s 0 2 6 8 5 rfl z t u p d)
  (fun u=>b e 2 4 (fun v=>b e 1 4 (fun x=>w e s 0 2 4 1 7 rfl z v x o g)
  (fun x=>w e s 0 4 1 8 6 rfl f x q u c))
  (fun v=>w e s 0 4 2 8 6 rfl f v r u c)))
  (fun t=>b e 4 8 (fun u=>b e 1 4 (fun v=>w e s 1 4 8 5 7 rfl v u p n o)
  (fun v=>b e 1 5 (fun x=>b e 2 7 (fun y=>w e s 0 2 7 1 5 rfl z y o x d)
  (fun y=>w e s 0 3 7 2 6 rfl a i y t c))
  (fun x=>w e s 0 3 5 1 4 rfl a m x v f)))
  (fun u=>w e s 0 4 8 2 6 rfl f u r t c)))))
  (fun p=>b e 4 8 (fun q=>b e 1 4 (fun r=>b e 2 4 (fun t=>w e s 0 2 4 1 7 rfl z t r o g)
  (fun t=>b e 2 5 (fun u=>b e 2 7 (fun v=>b e 2 8 (fun x=>w e s 1 4 8 2 7 rfl r q x v o)
  (fun x=>b e 3 8 (fun y=>b e 1 6 (fun A=>w e s 1 4 8 3 6 rfl r q y j A)
  (fun A=>b e 1 5 (fun B=>w e s 0 2 5 1 7 rfl z u B o g)
  (fun B=>w e s 0 3 5 1 6 rfl a m B A c)))
  (fun y=>w e s 0 3 8 2 4 rfl a y x t f)))
  (fun v=>w e s 0 3 7 2 4 rfl a i v t f))
  (fun u=>w e s 0 3 5 2 4 rfl a m u t f)))
  (fun r=>b e 1 5 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 1 5 rfl z u o t d)
  (fun u=>b e 2 8 (fun v=>b e 2 4 (fun x=>b e 3 8 (fun y=>w e s 2 4 6 3 8 rfl x l j y v)
  (fun y=>b e 2 5 (fun A=>w e s 0 2 5 1 7 rfl z A t o g)
  (fun A=>w e s 2 5 8 3 7 rfl A p y i u)))
  (fun x=>w e s 0 3 7 2 4 rfl a i u x f))
  (fun v=>w e s 2 7 3 5 8 rfl u i m p v)))
  (fun t=>w e s 0 3 5 1 4 rfl a m t r f)))
  (fun q=>w e s 0 3 5 8 4 rfl a m p q f)))
  (fun o=>b e 1 4 (fun p=>b e 1 3 (fun q=>b e 2 4 (fun r=>b e 2 6 (fun t=>w e s 1 3 6 2 4 rfl q j t r p)
  (fun t=>b e 5 8 (fun u=>b e 4 8 (fun v=>w e s 0 2 4 8 5 rfl z r v u d)
  (fun v=>b e 2 8 (fun x=>w e s 0 2 8 5 7 rfl z x u n g)
  (fun x=>w e s 0 4 8 2 6 rfl f v x t c)))
  (fun u=>b e 4 8 (fun v=>b e 1 8 (fun x=>w e s 1 3 6 4 8 rfl q j l v x)
  (fun x=>w e s 1 7 3 5 8 rfl o i m u x))
  (fun v=>w e s 0 3 5 8 4 rfl a m u v f))))
  (fun r=>b e 2 8 (fun t=>b e 5 8 (fun u=>w e s 0 2 8 5 7 rfl z t u n g)
  (fun u=>b e 4 8 (fun v=>b e 1 8 (fun x=>w e s 1 3 6 4 8 rfl q j l v x)
  (fun x=>w e s 1 7 3 5 8 rfl o i m u x))
  (fun v=>w e s 0 3 5 8 4 rfl a m u v f)))
  (fun t=>b e 3 8 (fun u=>b e 1 8 (fun v=>w e s 1 4 6 3 8 rfl p l j u v)
  (fun v=>w e s 1 7 4 2 8 rfl o h r t v))
  (fun u=>w e s 0 3 8 2 4 rfl a u t r f))))
  (fun q=>w e s 0 3 1 7 4 rfl a q o h f))
  (fun p=>w e s 0 3 7 1 4 rfl a i o p f)))
  (fun n=>w e s 0 3 5 7 4 rfl a m n h f)))
  (fun l=>w e s 0 3 7 4 6 rfl a i h l c))
  (fun j=>w e s 0 4 7 3 6 rfl f h i j c))))
  (fun g=>b e 3 8 (fun h=>b e 3 5 (fun i=>b e 2 8 (fun j=>w e s 0 2 8 3 5 rfl z j h i d)
  (fun j=>b e 1 4 (fun l=>b e 4 8 (fun m=>b e 1 5 (fun n=>w e s 1 4 8 3 5 rfl l m h i n)
  (fun n=>b e 3 6 (fun o=>b e 1 6 (fun p=>w e s 1 4 8 3 6 rfl l m h o p)
  (fun p=>b e 5 7 (fun q=>b e 4 7 (fun r=>w e s 3 5 7 4 8 rfl i q r m h)
  (fun r=>b e 1 7 (fun t=>b e 5 8 (fun u=>w e s 1 4 8 5 7 rfl l m u q t)
  (fun u=>b e 2 6 (fun v=>w e s 0 2 6 3 5 rfl z v o i d)
  (fun v=>w e s 1 5 8 2 6 rfl n u j v p)))
  (fun t=>w e s 0 4 7 1 6 rfl f r t p c)))
  (fun q=>w e s 0 6 1 5 7 rfl c p n q g)))
  (fun o=>b e 3 7 (fun p=>b e 1 7 (fun q=>w e s 1 4 8 3 7 rfl l m h p q)
  (fun q=>b e 1 3 (fun r=>b e 5 8 (fun t=>w e s 1 3 5 8 4 rfl r i t m l)
  (fun t=>b e 2 7 (fun u=>w e s 0 2 7 3 5 rfl z u p i d)
  (fun u=>w e s 1 5 8 2 7 rfl n t j u q)))
  (fun r=>w e s 0 6 3 1 7 rfl c o r q g)))
  (fun p=>b e 4 7 (fun q=>b e 5 7 (fun r=>w e s 3 5 7 4 8 rfl i r q m h)
  (fun r=>b e 1 6 (fun t=>b e 4 6 (fun u=>b e 1 3 (fun v=>w e s 1 3 8 4 6 rfl v h m u t)
  (fun v=>w e s 0 3 1 5 7 rfl a v n r g))
  (fun u=>w e s 0 4 6 3 7 rfl f u o p g))
  (fun t=>w e s 0 6 1 5 7 rfl c t n r g)))
  (fun q=>w e s 0 4 7 3 6 rfl f q p o c)))))
  (fun m=>b e 2 7 (fun n=>b e 2 6 (fun o=>b e 3 7 (fun p=>w e s 0 2 7 3 5 rfl z n p i d)
  (fun p=>b e 3 6 (fun q=>w e s 0 2 6 3 5 rfl z o q i d)
  (fun q=>b e 4 7 (fun r=>b e 1 6 (fun t=>w e s 1 4 7 2 6 rfl l r n o t)
  (fun t=>b e 1 3 (fun u=>b e 5 7 (fun v=>w e s 1 3 5 7 4 rfl u i v r l)
  (fun v=>b e 5 8 (fun x=>b e 6 8 (fun y=>w e s 0 2 6 8 5 rfl z o y x d)
  (fun y=>w e s 0 3 6 8 4 rfl a q y m f))
  (fun x=>w e s 0 4 8 5 7 rfl f m x v g)))
  (fun u=>w e s 0 6 1 3 7 rfl c t u p g)))
  (fun r=>w e s 0 4 7 3 6 rfl f r p q c))))
  (fun o=>w e s 0 4 8 2 6 rfl f m j o c))
  (fun n=>w e s 0 4 8 2 7 rfl f m j n g)))
  (fun l=>b e 2 7 (fun m=>b e 3 7 (fun n=>w e s 0 2 7 3 5 rfl z m n i d)
  (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>b e 2 5 (fun q=>w e s 1 3 5 2 7 rfl o i q m p)
  (fun q=>b e 1 5 (fun r=>w e s 0 2 7 1 5 rfl z m p r d)
  (fun r=>b e 4 8 (fun t=>b e 4 7 (fun u=>w e s 1 3 8 4 7 rfl o h t u p)
  (fun u=>b e 1 6 (fun v=>b e 4 6 (fun x=>w e s 1 3 8 4 6 rfl o h t x v)
  (fun x=>w e s 0 3 7 4 6 rfl a n u x c))
  (fun v=>w e s 0 6 1 4 7 rfl c v l u g)))
  (fun t=>w e s 1 4 8 2 5 rfl l t j q r))))
  (fun p=>w e s 0 3 7 1 4 rfl a n p l f))
  (fun o=>w e s 0 4 1 3 7 rfl f l o n g)))
  (fun m=>b e 6 8 (fun n=>b e 4 8 (fun o=>b e 4 7 (fun p=>b e 5 7 (fun q=>w e s 3 5 7 4 8 rfl i q p o h)
  (fun q=>b e 1 5 (fun r=>b e 1 6 (fun t=>w e s 1 5 3 8 6 rfl r i h n t)
  (fun t=>b e 3 6 (fun u=>b e 3 7 (fun v=>w e s 3 6 8 4 7 rfl u n o p v)
  (fun v=>b e 1 3 (fun x=>b e 1 7 (fun y=>w e s 1 3 8 4 7 rfl x h o p y)
  (fun y=>w e s 0 3 7 1 4 rfl a v y l f))
  (fun x=>w e s 0 4 1 3 7 rfl f l x v g)))
  (fun u=>w e s 0 3 6 1 4 rfl a u t l f)))
  (fun r=>w e s 0 4 1 5 7 rfl f l r q g)))
  (fun p=>b e 1 6 (fun q=>b e 1 5 (fun r=>w e s 1 5 3 8 6 rfl r i h n q)
  (fun r=>b e 2 5 (fun t=>b e 2 6 (fun u=>w e s 2 5 3 8 6 rfl t i h n u)
  (fun u=>w e s 0 4 7 2 6 rfl f p m u c))
  (fun t=>w e s 1 4 7 2 5 rfl l p m t r)))
  (fun q=>w e s 0 6 1 4 7 rfl c q l p g)))
  (fun o=>w e s 0 4 8 2 7 rfl f o j m g))
  (fun n=>w e s 0 6 8 2 7 rfl c n j m g)))))
  (fun i=>b e 3 6 (fun j=>b e 1 4 (fun l=>b e 2 4 (fun m=>b e 1 5 (fun n=>w e s 0 2 4 1 5 rfl z m l n d)
  (fun n=>b e 1 7 (fun o=>b e 1 6 (fun p=>b e 4 8 (fun q=>w e s 1 4 8 3 6 rfl l q h j p)
  (fun q=>b e 5 8 (fun r=>b e 2 6 (fun t=>b e 4 7 (fun u=>w e s 1 6 2 4 7 rfl p t m u o)
  (fun u=>b e 6 8 (fun v=>w e s 0 2 6 8 5 rfl z t v r d)
  (fun v=>w e s 0 6 8 4 7 rfl c v q u g)))
  (fun t=>b e 2 8 (fun u=>b e 6 8 (fun v=>w e s 1 4 2 8 6 rfl l m u v p)
  (fun v=>b e 1 3 (fun x=>w e s 1 3 8 2 4 rfl x h u m l)
  (fun x=>b e 4 7 (fun y=>b e 5 7 (fun A=>w e s 0 2 4 7 5 rfl z m y A d)
  (fun A=>w e s 0 3 1 5 7 rfl a x n A g))
  (fun y=>w e s 0 6 8 4 7 rfl c v q y g))))
  (fun u=>w e s 0 4 8 2 6 rfl f q u t c)))
  (fun r=>w e s 0 3 5 8 4 rfl a i r q f)))
  (fun p=>w e s 0 3 5 1 6 rfl a i n p c))
  (fun o=>w e s 0 3 5 1 7 rfl a i n o g)))
  (fun m=>b e 2 5 (fun n=>b e 1 6 (fun o=>b e 4 8 (fun p=>w e s 1 4 8 3 6 rfl l p h j o)
  (fun p=>b e 5 8 (fun q=>b e 2 6 (fun r=>w e s 2 5 8 3 6 rfl n q h j r)
  (fun r=>b e 1 5 (fun t=>w e s 1 5 8 3 6 rfl t q h j o)
  (fun t=>b e 4 7 (fun u=>b e 3 7 (fun v=>w e s 1 4 7 3 6 rfl l u v j o)
  (fun v=>b e 2 8 (fun x=>b e 2 7 (fun y=>b e 1 8 (fun A=>w e s 1 4 7 2 8 rfl l u y x A)
  (fun A=>b e 1 7 (fun B=>b e 1 3 (fun C=>w e s 1 3 8 2 7 rfl C h x y B)
  (fun C=>w e s 0 3 1 8 4 rfl a C A p f))
  (fun B=>w e s 0 3 5 1 7 rfl a i t B g)))
  (fun y=>w e s 0 3 7 2 4 rfl a v y m f))
  (fun x=>w e s 0 4 8 2 6 rfl f p x r c)))
  (fun u=>w e s 0 6 2 4 7 rfl c r m u g))))
  (fun q=>w e s 0 3 5 8 4 rfl a i q p f)))
  (fun o=>b e 1 5 (fun p=>b e 1 7 (fun q=>b e 2 7 (fun r=>w e s 0 2 7 1 5 rfl z r q p d)
  (fun r=>b e 4 6 (fun t=>b e 3 7 (fun u=>w e s 1 4 6 3 7 rfl l t j u q)
  (fun u=>w e s 0 3 7 2 4 rfl a u r m f))
  (fun t=>w e s 0 6 4 2 7 rfl c t m r g)))
  (fun q=>b e 4 7 (fun r=>b e 4 6 (fun t=>b e 1 8 (fun u=>w e s 1 4 6 3 8 rfl l t j h u)
  (fun u=>b e 4 8 (fun v=>b e 2 8 (fun x=>w e s 1 4 8 2 5 rfl l v x n p)
  (fun x=>b e 6 8 (fun y=>b e 3 7 (fun A=>w e s 3 6 8 4 7 rfl j y v r A)
  (fun A=>w e s 0 3 7 1 6 rfl a A q o c))
  (fun y=>w e s 0 4 2 8 6 rfl f m x y c)))
  (fun v=>w e s 0 4 8 1 6 rfl f v u o c)))
  (fun t=>w e s 0 4 6 1 7 rfl f t o q g))
  (fun r=>w e s 0 4 7 1 6 rfl f r q o c)))
  (fun p=>w e s 0 3 5 1 6 rfl a i p o c)))
  (fun n=>w e s 0 3 5 2 4 rfl a i n m f)))
  (fun l=>b e 1 5 (fun m=>b e 1 3 (fun n=>b e 2 6 (fun o=>b e 2 5 (fun p=>w e s 1 3 6 2 5 rfl n j o p m)
  (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>w e s 0 2 7 1 5 rfl z q r m d)
  (fun r=>b e 4 6 (fun t=>b e 3 7 (fun u=>b e 2 4 (fun v=>w e s 2 4 6 3 7 rfl v t j u q)
  (fun v=>w e s 0 3 5 2 4 rfl a i p v f))
  (fun u=>w e s 0 3 7 1 4 rfl a u r l f))
  (fun t=>w e s 0 6 4 1 7 rfl c t l r g)))
  (fun q=>w e s 0 3 5 2 7 rfl a i p q g)))
  (fun o=>b e 2 5 (fun p=>b e 2 8 (fun q=>w e s 1 3 8 2 5 rfl n h q p m)
  (fun q=>b e 4 8 (fun r=>b e 4 7 (fun t=>b e 1 7 (fun u=>w e s 1 3 8 4 7 rfl n h r t u)
  (fun u=>b e 4 6 (fun v=>b e 1 8 (fun x=>w e s 1 3 6 4 8 rfl n j v r x)
  (fun x=>b e 6 8 (fun y=>b e 3 7 (fun A=>w e s 3 6 8 4 7 rfl j y r t A)
  (fun A=>w e s 0 3 7 1 4 rfl a A u l f))
  (fun y=>w e s 0 4 1 8 6 rfl f l x y c)))
  (fun v=>w e s 0 6 4 1 7 rfl c v l u g)))
  (fun t=>b e 2 7 (fun u=>b e 3 7 (fun v=>w e s 1 3 7 2 5 rfl n v u p m)
  (fun v=>b e 4 6 (fun x=>b e 1 6 (fun y=>w e s 1 3 8 4 6 rfl n h r x y)
  (fun y=>w e s 0 6 1 4 7 rfl c y l t g))
  (fun x=>w e s 0 3 7 4 6 rfl a v t x c)))
  (fun u=>w e s 0 4 7 2 6 rfl f t u o c)))
  (fun r=>w e s 0 4 8 2 6 rfl f r q o c)))
  (fun p=>w e s 0 3 5 2 6 rfl a i p o c)))
  (fun n=>b e 3 7 (fun o=>b e 4 7 (fun p=>b e 4 6 (fun q=>b e 6 8 (fun r=>w e s 3 7 4 6 8 rfl o p q r h)
  (fun r=>b e 1 8 (fun t=>b e 5 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 1 5 rfl z v t m d)
  (fun v=>b e 2 7 (fun x=>b e 2 5 (fun y=>w e s 2 5 8 3 7 rfl y u h o x)
  (fun y=>b e 2 4 (fun A=>w e s 2 4 6 3 7 rfl A q j o x)
  (fun A=>w e s 0 3 5 2 4 rfl a i y A f)))
  (fun x=>w e s 0 6 8 2 7 rfl c r v x g)))
  (fun u=>w e s 0 3 5 8 6 rfl a i u r c))
  (fun t=>w e s 0 3 1 8 6 rfl a n t r c)))
  (fun q=>w e s 0 3 1 4 6 rfl a n l q c))
  (fun p=>w e s 0 3 1 4 7 rfl a n l p g))
  (fun o=>w e s 0 4 1 3 7 rfl f l n o g)))
  (fun m=>w e s 0 3 5 1 4 rfl a i m l f)))
  (fun j=>b e 5 7 (fun l=>b e 1 7 (fun m=>b e 2 7 (fun n=>b e 1 5 (fun o=>w e s 0 2 7 1 5 rfl z n m o d)
  (fun o=>b e 1 6 (fun p=>b e 1 4 (fun q=>b e 6 8 (fun r=>b e 5 8 (fun t=>w e s 1 6 8 5 7 rfl p r t l m)
  (fun t=>b e 3 7 (fun u=>w e s 1 6 8 3 7 rfl p r h u m)
  (fun u=>b e 2 8 (fun v=>w e s 1 6 8 2 7 rfl p r v n m)
  (fun v=>b e 2 6 (fun x=>b e 4 7 (fun y=>w e s 1 4 7 2 6 rfl q y n x p)
  (fun y=>w e s 0 4 7 3 6 rfl f y u j c))
  (fun x=>w e s 2 6 3 5 8 rfl x j i t v)))))
  (fun r=>b e 4 8 (fun t=>b e 5 8 (fun u=>w e s 1 4 8 5 7 rfl q t u l m)
  (fun u=>w e s 0 3 5 8 6 rfl a i u r c))
  (fun t=>w e s 0 3 6 8 4 rfl a j r t f)))
  (fun q=>w e s 0 3 5 1 4 rfl a i o q f))
  (fun p=>w e s 0 3 5 1 6 rfl a i o p c)))
  (fun n=>b e 2 6 (fun o=>b e 2 5 (fun p=>b e 1 6 (fun q=>w e s 1 6 2 5 7 rfl q o p l m)
  (fun q=>b e 1 4 (fun r=>b e 2 4 (fun t=>w e s 1 4 2 5 7 rfl r t p l m)
  (fun t=>b e 4 6 (fun u=>b e 1 5 (fun v=>w e s 1 4 6 2 5 rfl r u o p v)
  (fun v=>w e s 0 3 5 1 6 rfl a i v q c))
  (fun u=>w e s 0 6 4 2 7 rfl c u t n g)))
  (fun r=>w e s 0 3 6 1 4 rfl a j q r f)))
  (fun p=>w e s 0 3 5 2 7 rfl a i p n g))
  (fun o=>w e s 0 3 6 2 7 rfl a j o n g)))
  (fun m=>b e 1 6 (fun n=>b e 1 5 (fun o=>b e 2 6 (fun p=>w e s 0 2 6 1 5 rfl z p n o d)
  (fun p=>b e 2 4 (fun q=>b e 1 4 (fun r=>w e s 0 2 4 1 5 rfl z q r o d)
  (fun r=>b e 4 6 (fun t=>b e 2 5 (fun u=>w e s 1 5 2 4 6 rfl o u q t n)
  (fun u=>w e s 0 3 5 2 6 rfl a i u p c))
  (fun t=>w e s 0 6 4 1 7 rfl c t r m g)))
  (fun q=>w e s 0 3 6 2 4 rfl a j p q f)))
  (fun o=>w e s 0 3 5 1 7 rfl a i o m g))
  (fun n=>w e s 0 3 6 1 7 rfl a j n m g)))
  (fun l=>w e s 0 6 3 5 7 rfl c j i l g))))
  (fun h=>b e 4 8 (fun i=>b e 1 4 (fun j=>b e 2 6 (fun l=>b e 1 6 (fun m=>b e 2 8 (fun n=>w e s 1 4 8 2 6 rfl j i n l m)
  (fun n=>b e 2 7 (fun o=>b e 4 7 (fun p=>w e s 1 4 7 2 6 rfl j p o l m)
  (fun p=>b e 2 4 (fun q=>b e 1 8 (fun r=>w e s 1 6 2 4 8 rfl m l q i r)
  (fun r=>b e 1 7 (fun t=>b e 4 6 (fun u=>w e s 1 4 6 2 7 rfl j u l o t)
  (fun u=>b e 3 7 (fun v=>b e 1 3 (fun x=>w e s 1 3 7 2 4 rfl x v o q j)
  (fun x=>b e 3 6 (fun y=>b e 3 5 (fun A=>w e s 0 2 6 3 5 rfl z l y A d)
  (fun A=>b e 2 5 (fun B=>b e 5 7 (fun C=>w e s 1 4 2 5 7 rfl j q B C t)
  (fun C=>w e s 0 3 5 7 4 rfl a A C p f))
  (fun B=>w e s 1 3 5 2 8 rfl x A B n r)))
  (fun y=>w e s 0 3 6 4 7 rfl a y u p g)))
  (fun v=>w e s 0 3 7 4 6 rfl a v p u c)))
  (fun t=>w e s 0 3 8 1 7 rfl a h r t g)))
  (fun q=>w e s 0 3 8 2 4 rfl a h n q f)))
  (fun o=>w e s 0 3 8 2 7 rfl a h n o g)))
  (fun m=>b e 1 8 (fun n=>b e 1 7 (fun o=>b e 2 7 (fun p=>b e 2 4 (fun q=>w e s 1 7 2 4 8 rfl o p q i n)
  (fun q=>b e 2 8 (fun r=>w e s 1 4 8 2 7 rfl j i r p o)
  (fun r=>w e s 0 3 8 2 4 rfl a h r q f)))
  (fun p=>b e 2 8 (fun q=>b e 4 6 (fun r=>w e s 1 4 6 2 8 rfl j r l q n)
  (fun r=>b e 2 4 (fun t=>b e 6 8 (fun u=>w e s 1 4 2 6 8 rfl j t l u n)
  (fun u=>w e s 0 3 8 6 4 rfl a h u r f))
  (fun t=>w e s 0 6 4 2 7 rfl c r t p g)))
  (fun q=>w e s 0 3 8 2 7 rfl a h q p g)))
  (fun o=>b e 4 6 (fun p=>b e 2 8 (fun q=>w e s 1 4 6 2 8 rfl j p l q n)
  (fun q=>b e 2 7 (fun r=>b e 3 7 (fun t=>b e 3 6 (fun u=>b e 2 4 (fun v=>w e s 2 4 6 3 7 rfl v p u t r)
  (fun v=>w e s 0 3 8 2 4 rfl a h q v f))
  (fun u=>w e s 0 3 6 1 7 rfl a u m o g))
  (fun t=>w e s 0 3 7 1 6 rfl a t o m c))
  (fun r=>w e s 0 3 8 2 7 rfl a h q r g)))
  (fun p=>w e s 0 4 6 1 7 rfl f p m o g)))
  (fun n=>w e s 0 3 8 1 6 rfl a h n m c)))
  (fun l=>b e 2 8 (fun m=>b e 2 7 (fun n=>b e 1 7 (fun o=>w e s 1 4 8 2 7 rfl j i m n o)
  (fun o=>b e 1 8 (fun p=>b e 4 7 (fun q=>w e s 1 4 7 2 8 rfl j q n m p)
  (fun q=>b e 2 4 (fun r=>b e 1 6 (fun t=>b e 4 6 (fun u=>w e s 1 6 4 2 8 rfl t u r m p)
  (fun u=>b e 6 8 (fun v=>w e s 1 4 2 8 6 rfl j r m v t)
  (fun v=>w e s 0 3 8 6 4 rfl a h v u f)))
  (fun t=>w e s 0 4 7 1 6 rfl f q o t c))
  (fun r=>w e s 0 6 2 4 7 rfl c l r q g)))
  (fun p=>w e s 0 3 8 1 7 rfl a h p o g)))
  (fun n=>b e 4 7 (fun o=>b e 4 6 (fun p=>b e 3 7 (fun q=>b e 3 6 (fun r=>b e 1 6 (fun t=>w e s 1 4 7 3 6 rfl j o q r t)
  (fun t=>b e 1 8 (fun u=>b e 1 3 (fun v=>w e s 1 3 6 4 8 rfl v r p i u)
  (fun v=>b e 1 5 (fun x=>w e s 0 2 8 1 5 rfl z m u x d)
  (fun x=>b e 5 7 (fun y=>b e 3 5 (fun A=>w e s 3 5 7 4 6 rfl A y o p r)
  (fun A=>w e s 0 3 5 1 6 rfl a A x t c))
  (fun y=>w e s 0 3 1 5 7 rfl a v x y g))))
  (fun u=>w e s 0 3 8 1 6 rfl a h u t c)))
  (fun r=>w e s 0 3 6 2 7 rfl a r l n g))
  (fun q=>w e s 0 3 7 2 6 rfl a q n l c))
  (fun p=>w e s 0 4 6 2 7 rfl f p l n g))
  (fun o=>w e s 0 4 7 2 6 rfl f o n l c)))
  (fun m=>w e s 0 3 8 2 6 rfl a h m l c)))
  (fun j=>b e 1 8 (fun l=>b e 3 7 (fun m=>b e 1 3 (fun n=>b e 4 7 (fun o=>w e s 1 3 7 4 8 rfl n m o i l)
  (fun o=>b e 1 6 (fun p=>b e 2 6 (fun q=>b e 2 7 (fun r=>w e s 1 3 7 2 6 rfl n m r q p)
  (fun r=>b e 1 5 (fun t=>w e s 0 2 6 1 5 rfl z q p t d)
  (fun t=>b e 2 5 (fun u=>b e 3 5 (fun v=>w e s 1 3 5 2 6 rfl n v u q p)
  (fun v=>w e s 0 3 5 1 4 rfl a v t j f))
  (fun u=>w e s 1 4 7 2 5 rfl j o r u t))))
  (fun q=>b e 2 7 (fun r=>b e 2 8 (fun t=>w e s 1 3 7 2 8 rfl n m r t l)
  (fun t=>w e s 0 3 8 2 6 rfl a h t q c))
  (fun r=>w e s 0 4 7 2 6 rfl f o r q c)))
  (fun p=>w e s 0 6 1 4 7 rfl c p j o g)))
  (fun n=>b e 3 6 (fun o=>b e 4 7 (fun p=>b e 6 8 (fun q=>w e s 3 6 8 4 7 rfl o q i p m)
  (fun q=>b e 4 6 (fun r=>b e 3 5 (fun t=>b e 5 8 (fun u=>w e s 3 5 8 4 6 rfl t u i r o)
  (fun u=>b e 5 7 (fun v=>w e s 3 5 7 4 6 rfl t v p r o)
  (fun v=>w e s 0 3 8 5 7 rfl a h u v g)))
  (fun t=>b e 5 8 (fun u=>b e 1 5 (fun v=>b e 2 8 (fun x=>w e s 0 2 8 1 5 rfl z x l v d)
  (fun x=>b e 2 7 (fun y=>b e 2 5 (fun A=>w e s 2 5 8 4 7 rfl A u i p y)
  (fun A=>b e 2 4 (fun B=>w e s 0 2 4 8 5 rfl z B i u d)
  (fun B=>w e s 0 3 5 2 4 rfl a t A B f)))
  (fun y=>w e s 0 3 8 2 7 rfl a h x y g)))
  (fun v=>w e s 0 3 5 1 4 rfl a t v j f))
  (fun u=>w e s 0 3 5 8 6 rfl a t u q c)))
  (fun r=>w e s 0 3 1 4 6 rfl a n j r c)))
  (fun p=>w e s 0 3 1 4 7 rfl a n j p g))
  (fun o=>w e s 0 4 1 3 6 rfl f j n o c)))
  (fun m=>b e 6 8 (fun n=>b e 1 3 (fun o=>b e 1 7 (fun p=>b e 2 7 (fun q=>b e 2 6 (fun r=>w e s 1 7 2 6 8 rfl p q r n l)
  (fun r=>b e 2 4 (fun t=>w e s 1 7 2 4 8 rfl p q t i l)
  (fun t=>b e 4 7 (fun u=>b e 4 6 (fun v=>w e s 1 7 4 6 8 rfl p u v n l)
  (fun v=>b e 2 8 (fun x=>b e 1 5 (fun y=>w e s 0 2 7 1 5 rfl z q p y d)
  (fun y=>b e 2 5 (fun A=>b e 5 8 (fun B=>w e s 1 7 2 5 8 rfl p q A B l)
  (fun B=>b e 5 7 (fun C=>w e s 1 7 5 2 8 rfl p C A x l)
  (fun C=>w e s 0 3 8 5 7 rfl a h B C g)))
  (fun A=>w e s 1 4 6 2 5 rfl j v r A y)))
  (fun x=>w e s 0 3 8 2 4 rfl a h x t f)))
  (fun u=>w e s 0 6 2 4 7 rfl c r t u g))))
  (fun q=>b e 2 8 (fun r=>b e 2 6 (fun t=>b e 3 6 (fun u=>w e s 1 3 6 2 8 rfl o u t r l)
  (fun u=>b e 4 7 (fun v=>b e 4 6 (fun x=>w e s 1 7 4 6 8 rfl p v x n l)
  (fun x=>w e s 0 4 6 3 7 rfl f x u m g))
  (fun v=>w e s 0 4 7 3 6 rfl f v m u c)))
  (fun t=>w e s 0 3 7 2 6 rfl a m q t c))
  (fun r=>w e s 0 3 8 2 7 rfl a h r q g)))
  (fun p=>w e s 0 3 7 1 4 rfl a m p j f))
  (fun o=>w e s 0 4 1 3 7 rfl f j o m g))
  (fun n=>w e s 0 6 8 3 7 rfl c n h m g)))
  (fun l=>w e s 0 3 8 1 4 rfl a h l j f)))
  (fun i=>b e 3 7 (fun j=>b e 3 6 (fun l=>b e 4 7 (fun m=>b e 4 6 (fun n=>b e 3 5 (fun o=>b e 5 7 (fun p=>w e s 3 5 7 4 6 rfl o p m n l)
  (fun p=>b e 5 8 (fun q=>b e 2 7 (fun r=>w e s 0 2 7 3 5 rfl z r j o d)
  (fun r=>b e 2 8 (fun t=>b e 1 8 (fun u=>b e 1 6 (fun v=>w e s 1 6 3 5 8 rfl v l o q u)
  (fun v=>b e 1 5 (fun x=>w e s 0 2 8 1 5 rfl z t u x d)
  (fun x=>w e s 0 6 1 5 7 rfl c v x p g)))
  (fun u=>b e 1 7 (fun v=>b e 1 4 (fun x=>w e s 1 4 6 3 7 rfl x n l j v)
  (fun x=>w e s 0 3 8 1 4 rfl a h u x f))
  (fun v=>w e s 0 3 8 1 7 rfl a h u v g)))
  (fun t=>w e s 0 3 8 2 7 rfl a h t r g)))
  (fun q=>w e s 0 3 8 5 7 rfl a h q p g)))
  (fun o=>b e 1 8 (fun p=>b e 2 8 (fun q=>b e 1 5 (fun r=>w e s 0 2 8 1 5 rfl z q p r d)
  (fun r=>b e 1 4 (fun t=>b e 1 6 (fun u=>w e s 1 4 7 3 6 rfl t m j l u)
  (fun u=>w e s 0 3 5 1 6 rfl a o r u c))
  (fun t=>w e s 0 3 5 1 4 rfl a o r t f)))
  (fun q=>b e 2 7 (fun r=>b e 2 4 (fun t=>w e s 2 4 6 3 7 rfl t n l j r)
  (fun t=>w e s 0 3 8 2 4 rfl a h q t f))
  (fun r=>w e s 0 3 8 2 7 rfl a h q r g)))
  (fun p=>b e 1 7 (fun q=>b e 1 4 (fun r=>w e s 1 4 6 3 7 rfl r n l j q)
  (fun r=>w e s 0 3 8 1 4 rfl a h p r f))
  (fun q=>w e s 0 3 8 1 7 rfl a h p q g))))
  (fun n=>w e s 0 3 8 4 6 rfl a h i n c))
  (fun m=>w e s 0 3 8 4 7 rfl a h i m g))
  (fun l=>w e s 0 4 8 3 6 rfl f i h l c))
  (fun j=>w e s 0 4 8 3 7 rfl f i h j g))))))
  (fun d=>b e 0 4 (fun f=>b e 0 7 (fun g=>b e 2 5 (fun h=>b e 1 5 (fun i=>b e 1 7 (fun j=>w e s 0 2 5 1 7 rfl z h i j g)
  (fun j=>b e 1 4 (fun l=>w e s 0 2 5 1 4 rfl z h i l f)
  (fun l=>b e 5 7 (fun m=>b e 2 4 (fun n=>w e s 0 4 2 5 7 rfl f n h m g)
  (fun n=>b e 4 7 (fun o=>w e s 0 2 5 7 4 rfl z h m o f)
  (fun o=>b e 3 7 (fun p=>b e 2 6 (fun q=>b e 3 6 (fun r=>w e s 0 2 6 3 7 rfl z q r p g)
  (fun r=>b e 5 8 (fun t=>b e 2 8 (fun u=>w e s 0 2 8 5 7 rfl z u t m g)
  (fun u=>b e 1 8 (fun v=>b e 1 6 (fun x=>w e s 1 6 2 5 8 rfl x q h t v)
  (fun x=>b e 6 8 (fun y=>w e s 1 5 2 6 8 rfl i h q y v)
  (fun y=>w e s 1 4 2 8 6 rfl l n u y x)))
  (fun v=>w e s 1 7 4 2 8 rfl j o n u v)))
  (fun t=>b e 3 8 (fun u=>b e 2 8 (fun v=>w e s 0 2 8 3 7 rfl z v u p g)
  (fun v=>b e 1 8 (fun x=>w e s 1 5 7 3 8 rfl i m p u x)
  (fun x=>w e s 1 7 4 2 8 rfl j o n v x)))
  (fun u=>w e s 0 5 8 3 6 rfl d t u r c))))
  (fun q=>b e 1 6 (fun r=>b e 3 6 (fun t=>w e s 1 5 7 3 6 rfl i m p t r)
  (fun t=>b e 1 3 (fun u=>b e 2 7 (fun v=>w e s 1 3 7 2 5 rfl u p v h i)
  (fun v=>b e 2 8 (fun x=>b e 3 8 (fun y=>w e s 0 2 8 3 7 rfl z x y p g)
  (fun y=>b e 4 8 (fun A=>b e 5 8 (fun B=>w e s 0 2 5 8 4 rfl z h B A f)
  (fun B=>w e s 0 5 8 3 6 rfl d B y t c))
  (fun A=>w e s 2 4 8 3 6 rfl n A y t q)))
  (fun x=>b e 5 8 (fun y=>b e 1 8 (fun A=>w e s 1 3 7 5 8 rfl u p m y A)
  (fun A=>w e s 1 4 7 2 8 rfl l o v x A))
  (fun y=>w e s 0 5 8 2 6 rfl d y x q c))))
  (fun u=>w e s 1 3 6 2 4 rfl u t q n l)))
  (fun r=>w e s 1 6 2 4 7 rfl r q n o j)))
  (fun p=>b e 4 6 (fun q=>b e 1 6 (fun r=>b e 2 6 (fun t=>b e 2 7 (fun u=>w e s 0 4 6 2 7 rfl f q t u g)
  (fun u=>b e 1 3 (fun v=>b e 3 6 (fun x=>w e s 1 3 6 2 5 rfl v x t h i)
  (fun x=>b e 3 5 (fun y=>w e s 1 3 5 2 6 rfl v y h t r)
  (fun y=>b e 5 8 (fun A=>b e 4 8 (fun B=>w e s 0 2 5 8 4 rfl z h A B f)
  (fun B=>b e 6 8 (fun C=>b e 1 8 (fun D=>w e s 1 5 2 6 8 rfl i h t C D)
  (fun D=>w e s 1 7 2 4 8 rfl j u n B D))
  (fun C=>w e s 3 6 8 4 7 rfl x C B o p)))
  (fun A=>b e 4 8 (fun B=>b e 6 8 (fun C=>w e s 0 2 6 8 4 rfl z t C B f)
  (fun C=>w e s 0 3 5 8 6 rfl a y A C c))
  (fun B=>w e s 3 5 8 4 7 rfl y A B o p)))))
  (fun v=>w e s 1 3 7 2 4 rfl v p u n l)))
  (fun t=>b e 3 6 (fun u=>b e 2 7 (fun v=>b e 2 8 (fun x=>b e 1 8 (fun y=>w e s 1 5 7 2 8 rfl i m v x y)
  (fun y=>b e 6 8 (fun A=>w e s 0 2 8 6 4 rfl z x A q f)
  (fun A=>w e s 1 4 2 6 8 rfl l n t A y)))
  (fun x=>b e 3 8 (fun y=>b e 5 8 (fun A=>w e s 1 5 8 3 6 rfl i A y u r)
  (fun A=>w e s 0 5 8 2 6 rfl d A x t c))
  (fun y=>w e s 0 3 8 2 6 rfl a y x t c)))
  (fun v=>w e s 0 3 7 2 6 rfl a p v t c))
  (fun u=>w e s 2 4 7 3 6 rfl n o p u t)))
  (fun r=>w e s 0 3 7 1 6 rfl a p j r c))
  (fun q=>w e s 0 3 7 4 6 rfl a p o q c)))))
  (fun m=>b e 1 6 (fun n=>b e 1 3 (fun o=>b e 2 6 (fun p=>b e 3 6 (fun q=>w e s 1 3 6 2 5 rfl o q p h i)
  (fun q=>b e 3 5 (fun r=>w e s 1 3 5 2 6 rfl o r h p n)
  (fun r=>b e 3 7 (fun t=>b e 2 7 (fun u=>w e s 1 3 7 2 5 rfl o t u h i)
  (fun u=>b e 4 8 (fun v=>b e 3 8 (fun x=>w e s 0 4 8 3 7 rfl f v x t g)
  (fun x=>b e 5 8 (fun y=>w e s 0 2 5 8 4 rfl z h y v f)
  (fun y=>w e s 0 5 8 3 6 rfl d y x q c)))
  (fun v=>b e 5 8 (fun x=>b e 1 8 (fun y=>w e s 1 6 2 5 8 rfl n p h x y)
  (fun y=>b e 3 8 (fun A=>b e 2 8 (fun B=>w e s 0 2 8 3 7 rfl z B A t g)
  (fun B=>w e s 1 4 8 2 7 rfl l v B u j))
  (fun A=>w e s 1 7 5 3 8 rfl j m r A y)))
  (fun x=>w e s 1 4 8 5 7 rfl l v x m j))))
  (fun t=>w e s 0 5 7 3 6 rfl d m t q c))))
  (fun p=>b e 2 7 (fun q=>b e 3 7 (fun r=>w e s 1 3 7 2 5 rfl o r q h i)
  (fun r=>b e 3 6 (fun t=>b e 5 8 (fun u=>b e 3 8 (fun v=>w e s 1 5 8 3 6 rfl i u v t n)
  (fun v=>b e 4 8 (fun x=>w e s 0 2 5 8 4 rfl z h u x f)
  (fun x=>w e s 1 4 8 3 7 rfl l x v r j)))
  (fun u=>b e 4 8 (fun v=>b e 2 8 (fun x=>w e s 0 4 8 2 7 rfl f v x q g)
  (fun x=>w e s 0 5 8 2 6 rfl d u x p c))
  (fun v=>w e s 1 4 8 5 7 rfl l v u m j)))
  (fun t=>w e s 0 5 7 3 6 rfl d m r t c)))
  (fun q=>w e s 0 5 7 2 6 rfl d m q p c)))
  (fun o=>w e s 0 3 1 7 5 rfl a o j m d))
  (fun n=>w e s 0 5 7 1 6 rfl d m j n c)))))
  (fun i=>b e 5 8 (fun j=>b e 4 8 (fun l=>w e s 0 2 5 8 4 rfl z h j l f)
  (fun l=>b e 5 7 (fun m=>b e 2 4 (fun n=>w e s 0 4 2 5 7 rfl f n h m g)
  (fun n=>b e 2 8 (fun o=>w e s 0 2 8 5 7 rfl z o j m g)
  (fun o=>b e 4 7 (fun p=>w e s 0 2 5 7 4 rfl z h m p f)
  (fun p=>b e 3 7 (fun q=>b e 3 5 (fun r=>w e s 0 2 5 3 7 rfl z h r q g)
  (fun r=>b e 1 6 (fun t=>b e 2 6 (fun u=>b e 1 8 (fun v=>w e s 1 6 2 5 8 rfl t u h j v)
  (fun v=>b e 1 7 (fun x=>w e s 0 2 6 1 7 rfl z u t x g)
  (fun x=>w e s 1 7 4 2 8 rfl x p n o v)))
  (fun u=>b e 3 8 (fun v=>b e 2 7 (fun x=>w e s 2 5 8 3 7 rfl h j v q x)
  (fun x=>b e 6 8 (fun y=>b e 3 6 (fun A=>w e s 3 6 8 5 7 rfl A y j m q)
  (fun A=>b e 1 7 (fun B=>w e s 1 6 8 3 7 rfl t y v q B)
  (fun B=>b e 1 4 (fun C=>b e 1 3 (fun D=>w e s 0 4 1 3 7 rfl f C D q g)
  (fun D=>w e s 0 5 1 3 6 rfl d i D A c))
  (fun C=>w e s 1 4 8 2 7 rfl C l o x B))))
  (fun y=>w e s 2 6 8 4 7 rfl u y l p x)))
  (fun v=>w e s 0 3 8 2 6 rfl a v o u c)))
  (fun t=>w e s 0 3 5 1 6 rfl a r i t c)))
  (fun q=>b e 3 8 (fun r=>b e 4 6 (fun t=>b e 1 7 (fun u=>b e 1 3 (fun v=>w e s 1 3 8 5 7 rfl v r j m u)
  (fun v=>b e 1 8 (fun x=>b e 2 7 (fun y=>w e s 1 7 2 5 8 rfl u y h j x)
  (fun y=>b e 1 4 (fun A=>b e 3 6 (fun B=>w e s 1 4 6 3 8 rfl A t B r x)
  (fun B=>w e s 0 5 1 3 6 rfl d i v B c))
  (fun A=>w e s 1 3 7 2 4 rfl v q y n A)))
  (fun x=>w e s 1 3 7 4 8 rfl v q p l x)))
  (fun u=>w e s 0 3 7 1 5 rfl a q u i d))
  (fun t=>w e s 0 3 7 4 6 rfl a q p t c))
  (fun r=>w e s 2 4 7 3 8 rfl n p q r o))))))
  (fun m=>b e 1 6 (fun n=>b e 1 8 (fun o=>b e 2 6 (fun p=>w e s 1 6 2 5 8 rfl n p h j o)
  (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>w e s 1 7 2 5 8 rfl r q h j o)
  (fun r=>b e 3 7 (fun t=>b e 3 8 (fun u=>w e s 2 5 8 3 7 rfl h j u t q)
  (fun u=>b e 4 6 (fun v=>b e 3 6 (fun x=>w e s 0 4 6 3 7 rfl f v x t g)
  (fun x=>b e 2 4 (fun y=>b e 2 8 (fun A=>w e s 1 6 4 2 8 rfl n v y A o)
  (fun A=>w e s 0 3 8 2 6 rfl a u A p c))
  (fun y=>w e s 2 4 8 3 6 rfl y l u x p)))
  (fun v=>w e s 0 3 8 4 6 rfl a u l v c)))
  (fun t=>w e s 0 3 7 1 5 rfl a t r i d)))
  (fun q=>w e s 0 5 7 2 6 rfl d m q p c)))
  (fun o=>b e 3 8 (fun p=>b e 3 7 (fun q=>b e 2 7 (fun r=>w e s 2 5 8 3 7 rfl h j p q r)
  (fun r=>b e 2 8 (fun t=>w e s 0 2 8 3 7 rfl z t p q g)
  (fun t=>w e s 1 5 7 2 8 rfl i m r t o)))
  (fun q=>b e 3 6 (fun r=>b e 2 6 (fun t=>w e s 2 5 8 3 6 rfl h j p r t)
  (fun t=>b e 2 7 (fun u=>b e 1 7 (fun v=>b e 4 6 (fun x=>w e s 0 4 6 1 7 rfl f x n v g)
  (fun x=>b e 1 4 (fun y=>w e s 0 2 7 1 4 rfl z u v y f)
  (fun y=>w e s 0 5 1 4 6 rfl d i y x c)))
  (fun v=>w e s 0 3 7 1 5 rfl a q v i d))
  (fun u=>w e s 0 3 7 2 6 rfl a q u t c)))
  (fun r=>w e s 0 5 7 3 6 rfl d m q r c)))
  (fun p=>w e s 0 3 8 1 5 rfl a p o i d)))
  (fun n=>b e 1 7 (fun o=>b e 3 6 (fun p=>b e 3 5 (fun q=>b e 3 7 (fun r=>w e s 0 2 5 3 7 rfl z h q r g)
  (fun r=>b e 1 8 (fun t=>b e 2 7 (fun u=>w e s 1 7 2 5 8 rfl o u h j t)
  (fun u=>b e 2 6 (fun v=>b e 3 8 (fun x=>w e s 2 5 8 3 6 rfl h j x p v)
  (fun x=>b e 2 4 (fun y=>b e 4 6 (fun A=>w e s 2 4 6 3 5 rfl y A p q h)
  (fun A=>w e s 0 3 8 4 6 rfl a x l A c))
  (fun y=>w e s 2 4 8 3 7 rfl y l x r u)))
  (fun v=>w e s 0 3 7 2 6 rfl a r u v c)))
  (fun t=>b e 3 8 (fun u=>b e 2 6 (fun v=>w e s 2 5 8 3 6 rfl h j u p v)
  (fun v=>b e 2 4 (fun x=>b e 4 6 (fun y=>w e s 2 4 6 3 5 rfl x y p q h)
  (fun y=>b e 2 7 (fun A=>b e 1 3 (fun B=>w e s 1 3 5 2 7 rfl B q h A o)
  (fun B=>b e 1 4 (fun C=>w e s 0 2 4 1 7 rfl z x C o g)
  (fun C=>w e s 0 3 1 4 6 rfl a B C y c)))
  (fun A=>w e s 0 3 7 2 6 rfl a r A v c)))
  (fun x=>w e s 1 6 2 4 8 rfl n v x l t)))
  (fun u=>w e s 0 3 8 1 5 rfl a u t i d))))
  (fun q=>w e s 0 3 5 1 6 rfl a q i n c))
  (fun p=>w e s 0 3 6 1 5 rfl a p n i d))
  (fun o=>w e s 0 5 7 1 6 rfl d m o n c)))))
  (fun j=>b e 1 6 (fun l=>b e 1 7 (fun m=>b e 4 6 (fun n=>w e s 0 4 6 1 7 rfl f n l m g)
  (fun n=>b e 4 8 (fun o=>b e 1 4 (fun p=>b e 1 8 (fun q=>w e s 0 4 8 1 7 rfl f o q m g)
  (fun q=>b e 2 6 (fun r=>w e s 0 2 6 1 4 rfl z r l p f)
  (fun r=>b e 2 8 (fun t=>b e 2 7 (fun u=>w e s 0 2 7 1 4 rfl z u m p f)
  (fun u=>b e 3 8 (fun v=>b e 3 7 (fun x=>w e s 0 2 8 3 7 rfl z t v x g)
  (fun x=>w e s 0 3 7 2 6 rfl a x u r c))
  (fun v=>w e s 0 3 8 1 5 rfl a v q i d)))
  (fun t=>w e s 0 5 8 2 6 rfl d j t r c))))
  (fun p=>w e s 0 5 1 4 6 rfl d i p n c))
  (fun o=>w e s 0 5 8 4 6 rfl d j o n c)))
  (fun m=>b e 3 7 (fun n=>b e 3 5 (fun o=>w e s 0 2 5 3 7 rfl z h o n g)
  (fun o=>b e 6 8 (fun p=>b e 2 8 (fun q=>b e 4 6 (fun r=>w e s 0 2 8 6 4 rfl z q p r f)
  (fun r=>b e 1 4 (fun t=>b e 1 3 (fun u=>w e s 0 4 1 3 7 rfl f t u n g)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 4 rfl z q v t f)
  (fun v=>w e s 0 3 1 8 5 rfl a u v j d)))
  (fun t=>w e s 0 5 1 4 6 rfl d i t r c)))
  (fun q=>b e 2 7 (fun r=>b e 2 6 (fun t=>b e 1 3 (fun u=>w e s 1 3 7 2 6 rfl u n r t l)
  (fun u=>b e 3 6 (fun v=>w e s 0 2 6 3 7 rfl z t v n g)
  (fun v=>w e s 0 5 1 3 6 rfl d i u v c)))
  (fun t=>w e s 0 5 8 2 6 rfl d j q t c))
  (fun r=>w e s 1 5 8 2 7 rfl i j q r m)))
  (fun p=>w e s 0 3 5 8 6 rfl a o j p c)))
  (fun n=>w e s 0 3 7 1 5 rfl a n m i d)))
  (fun l=>b e 1 8 (fun m=>b e 3 6 (fun n=>b e 3 5 (fun o=>b e 3 7 (fun p=>w e s 0 2 5 3 7 rfl z h o p g)
  (fun p=>b e 1 7 (fun q=>b e 4 8 (fun r=>w e s 0 4 8 1 7 rfl f r m q g)
  (fun r=>b e 4 6 (fun t=>b e 2 4 (fun u=>w e s 2 4 6 3 5 rfl u t n o h)
  (fun u=>b e 2 8 (fun v=>w e s 0 2 8 1 7 rfl z v m q g)
  (fun v=>b e 1 4 (fun x=>b e 3 8 (fun y=>w e s 1 4 6 3 8 rfl x t n y m)
  (fun y=>b e 2 7 (fun A=>w e s 0 2 7 1 4 rfl z A q x f)
  (fun A=>w e s 2 4 8 3 7 rfl u r y p A)))
  (fun x=>w e s 1 4 2 8 5 rfl x u v j i))))
  (fun t=>w e s 0 5 8 4 6 rfl d j r t c)))
  (fun q=>w e s 0 3 7 1 5 rfl a p q i d)))
  (fun o=>w e s 0 3 5 1 6 rfl a o i l c))
  (fun n=>w e s 0 3 6 1 5 rfl a n l i d))
  (fun m=>w e s 0 5 8 1 6 rfl d j m l c)))))
  (fun h=>b e 2 6 (fun i=>b e 2 8 (fun j=>b e 4 6 (fun l=>b e 2 7 (fun m=>w e s 0 4 6 2 7 rfl f l i m g)
  (fun m=>b e 3 7 (fun n=>b e 3 6 (fun o=>w e s 0 2 6 3 7 rfl z i o n g)
  (fun o=>b e 6 8 (fun p=>w e s 0 2 8 6 4 rfl z j p l f)
  (fun p=>b e 5 8 (fun q=>b e 5 7 (fun r=>w e s 0 2 8 5 7 rfl z j q r g)
  (fun r=>b e 3 8 (fun t=>w e s 0 2 8 3 7 rfl z j t n g)
  (fun t=>b e 4 7 (fun u=>w e s 0 2 6 4 7 rfl z i l u g)
  (fun u=>b e 1 8 (fun v=>b e 1 7 (fun x=>w e s 0 2 8 1 7 rfl z j v x g)
  (fun x=>b e 1 4 (fun y=>w e s 0 2 8 1 4 rfl z j v y f)
  (fun y=>b e 1 5 (fun A=>b e 1 6 (fun B=>w e s 1 5 8 2 6 rfl A q j i B)
  (fun B=>w e s 0 5 7 1 6 rfl d r x B c))
  (fun A=>w e s 1 4 7 2 5 rfl y u m h A))))
  (fun v=>b e 1 5 (fun x=>b e 1 6 (fun y=>w e s 1 5 8 2 6 rfl x q j i y)
  (fun y=>w e s 0 3 8 1 6 rfl a t v y c))
  (fun x=>w e s 0 3 8 1 5 rfl a t v x d))))))
  (fun q=>w e s 0 3 6 8 5 rfl a o p q d))))
  (fun n=>w e s 0 3 7 2 5 rfl a n m h d)))
  (fun l=>b e 2 4 (fun m=>b e 1 4 (fun n=>b e 1 8 (fun o=>w e s 0 2 8 1 4 rfl z j o n f)
  (fun o=>b e 1 6 (fun p=>w e s 0 2 6 1 4 rfl z i p n f)
  (fun p=>b e 5 8 (fun q=>b e 1 5 (fun r=>w e s 1 4 2 8 5 rfl n m j q r)
  (fun r=>b e 3 5 (fun t=>b e 3 6 (fun u=>w e s 2 6 3 5 8 rfl i u t q j)
  (fun u=>w e s 0 3 6 1 5 rfl a u p r d))
  (fun t=>w e s 0 3 5 1 6 rfl a t r p c)))
  (fun q=>w e s 0 5 8 1 6 rfl d q o p c))))
  (fun n=>b e 1 5 (fun o=>b e 3 7 (fun p=>b e 3 8 (fun q=>w e s 0 2 8 3 7 rfl z j q p g)
  (fun q=>b e 4 8 (fun r=>b e 4 7 (fun t=>w e s 0 2 8 4 7 rfl z j r t g)
  (fun t=>b e 5 7 (fun u=>b e 5 8 (fun v=>w e s 0 2 8 5 7 rfl z j v u g)
  (fun v=>b e 3 6 (fun x=>w e s 0 2 6 3 7 rfl z i x p g)
  (fun x=>w e s 0 5 8 3 6 rfl d v q x c)))
  (fun u=>w e s 0 5 7 4 6 rfl d u t l c)))
  (fun r=>w e s 0 3 8 4 6 rfl a q r l c)))
  (fun p=>b e 4 7 (fun q=>b e 2 7 (fun r=>b e 4 8 (fun t=>w e s 0 2 8 4 7 rfl z j t q g)
  (fun t=>b e 5 8 (fun u=>b e 1 7 (fun v=>w e s 1 5 8 2 7 rfl o u j r v)
  (fun v=>b e 1 6 (fun x=>w e s 1 5 8 2 6 rfl o u j i x)
  (fun x=>w e s 0 3 7 1 6 rfl a p v x c)))
  (fun u=>w e s 0 5 8 4 6 rfl d u t l c)))
  (fun r=>w e s 0 3 7 2 5 rfl a p r h d))
  (fun q=>w e s 0 3 7 4 6 rfl a p q l c)))
  (fun o=>w e s 0 5 1 4 6 rfl d o n l c)))
  (fun m=>w e s 0 5 2 4 6 rfl d h m l c)))
  (fun j=>b e 6 8 (fun l=>b e 3 8 (fun m=>b e 4 8 (fun n=>w e s 0 2 6 8 4 rfl z i l n f)
  (fun n=>b e 4 6 (fun o=>b e 2 7 (fun p=>w e s 0 4 6 2 7 rfl f o i p g)
  (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 0 2 6 4 7 rfl z i o r g)
  (fun r=>b e 5 8 (fun t=>b e 5 7 (fun u=>b e 3 6 (fun v=>w e s 0 2 6 3 7 rfl z i v q g)
  (fun v=>b e 1 7 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 7 rfl z i y x g)
  (fun y=>b e 1 5 (fun A=>w e s 1 5 8 3 7 rfl A t m q x)
  (fun A=>w e s 0 3 6 1 5 rfl a v y A d)))
  (fun x=>b e 1 4 (fun y=>b e 1 5 (fun A=>w e s 0 4 1 5 7 rfl f y A u g)
  (fun A=>b e 1 3 (fun B=>w e s 0 4 1 3 7 rfl f y B q g)
  (fun B=>w e s 0 5 1 3 6 rfl d A B v c)))
  (fun y=>w e s 1 4 8 2 7 rfl y n j p x))))
  (fun u=>w e s 2 5 7 4 8 rfl h u r n j))
  (fun t=>w e s 2 5 8 4 7 rfl h t n r p)))
  (fun q=>w e s 0 3 7 2 5 rfl a q p h d)))
  (fun o=>b e 5 8 (fun p=>b e 2 4 (fun q=>b e 3 7 (fun r=>b e 2 7 (fun t=>w e s 2 6 8 3 7 rfl i l m r t)
  (fun t=>b e 3 6 (fun u=>w e s 0 2 6 3 7 rfl z i u r g)
  (fun u=>b e 1 4 (fun v=>b e 1 8 (fun x=>w e s 1 4 2 6 8 rfl v q i l x)
  (fun x=>b e 1 3 (fun y=>w e s 0 4 1 3 7 rfl f v y r g)
  (fun y=>w e s 1 3 6 4 8 rfl y u o n x)))
  (fun v=>b e 1 7 (fun x=>b e 1 6 (fun y=>w e s 0 2 6 1 7 rfl z i y x g)
  (fun y=>b e 1 5 (fun A=>w e s 1 5 8 3 7 rfl A p m r x)
  (fun A=>w e s 0 3 6 1 5 rfl a u y A d)))
  (fun x=>w e s 1 4 8 2 7 rfl v n j t x)))))
  (fun r=>b e 2 7 (fun t=>b e 5 7 (fun u=>w e s 2 6 8 5 7 rfl i l p u t)
  (fun u=>b e 3 6 (fun v=>b e 1 7 (fun x=>b e 1 3 (fun y=>w e s 1 3 6 2 7 rfl y v i t x)
  (fun y=>b e 1 4 (fun A=>w e s 0 2 4 1 7 rfl z q A x g)
  (fun A=>w e s 0 3 1 4 6 rfl a y A o c)))
  (fun x=>b e 1 5 (fun y=>b e 1 6 (fun A=>w e s 1 5 8 3 6 rfl y p m v A)
  (fun A=>w e s 0 3 7 1 6 rfl a r x A c))
  (fun y=>w e s 0 3 7 1 5 rfl a r x y d)))
  (fun v=>w e s 0 5 7 3 6 rfl d u r v c)))
  (fun t=>w e s 0 3 7 2 5 rfl a r t h d)))
  (fun q=>w e s 0 5 2 4 6 rfl d h q o c))
  (fun p=>w e s 0 5 8 4 6 rfl d p n o c))))
  (fun m=>w e s 0 3 8 2 5 rfl a m j h d))
  (fun l=>w e s 0 5 2 8 6 rfl d h j l c)))
  (fun i=>b e 3 6 (fun j=>b e 3 5 (fun l=>b e 4 6 (fun m=>b e 3 7 (fun n=>w e s 0 4 6 3 7 rfl f m j n g)
  (fun n=>b e 2 7 (fun o=>b e 2 8 (fun p=>b e 4 8 (fun q=>w e s 0 4 8 2 7 rfl f q p o g)
  (fun q=>b e 6 8 (fun r=>w e s 0 2 8 6 4 rfl z p r m f)
  (fun r=>b e 1 8 (fun t=>b e 1 7 (fun u=>w e s 0 2 8 1 7 rfl z p t u g)
  (fun u=>b e 1 6 (fun v=>b e 2 4 (fun x=>w e s 1 6 4 2 8 rfl v m x p t)
  (fun x=>b e 1 5 (fun y=>b e 5 7 (fun A=>w e s 1 5 7 2 8 rfl y A o p t)
  (fun A=>b e 1 4 (fun B=>w e s 0 2 8 1 4 rfl z p t B f)
  (fun B=>w e s 1 4 2 5 7 rfl B x h A u)))
  (fun y=>w e s 0 3 7 1 5 rfl a n u y d)))
  (fun v=>w e s 0 3 7 1 6 rfl a n u v c)))
  (fun t=>b e 1 5 (fun u=>b e 1 4 (fun v=>w e s 1 4 6 3 5 rfl v m j l u)
  (fun v=>b e 2 4 (fun x=>b e 3 8 (fun y=>w e s 2 4 6 3 8 rfl x m j y p)
  (fun y=>b e 1 7 (fun A=>b e 1 6 (fun B=>w e s 0 4 6 1 7 rfl f m B A g)
  (fun B=>w e s 0 3 8 1 6 rfl a y t B c))
  (fun A=>w e s 1 4 8 3 7 rfl v q y n A)))
  (fun x=>w e s 1 4 2 6 8 rfl v x i r t)))
  (fun u=>w e s 0 5 1 8 6 rfl d u t r c)))))
  (fun p=>b e 5 8 (fun q=>b e 4 8 (fun r=>w e s 3 5 8 4 6 rfl l q r m j)
  (fun r=>b e 6 8 (fun t=>b e 3 8 (fun u=>b e 1 7 (fun v=>b e 1 6 (fun x=>w e s 0 4 6 1 7 rfl f m x v g)
  (fun x=>b e 1 4 (fun y=>w e s 0 2 7 1 4 rfl z o v y f)
  (fun y=>w e s 1 4 8 2 6 rfl y r p i x)))
  (fun v=>b e 1 6 (fun x=>b e 1 5 (fun y=>w e s 1 5 3 8 6 rfl y l u t x)
  (fun y=>w e s 0 3 7 1 5 rfl a n v y d))
  (fun x=>w e s 0 3 7 1 6 rfl a n v x c)))
  (fun u=>w e s 0 3 8 2 5 rfl a u p h d))
  (fun t=>w e s 0 5 2 8 6 rfl d h p t c)))
  (fun q=>w e s 0 5 8 2 6 rfl d q p i c)))
  (fun o=>w e s 0 3 7 2 5 rfl a n o h d)))
  (fun m=>b e 2 4 (fun n=>b e 2 8 (fun o=>b e 1 4 (fun p=>b e 1 8 (fun q=>w e s 0 2 8 1 4 rfl z o q p f)
  (fun q=>b e 1 7 (fun r=>w e s 0 2 4 1 7 rfl z n p r g)
  (fun r=>b e 3 7 (fun t=>b e 1 3 (fun u=>w e s 0 4 1 3 7 rfl f p u t g)
  (fun u=>b e 5 8 (fun v=>b e 5 7 (fun x=>w e s 0 2 8 5 7 rfl z o v x g)
  (fun x=>w e s 0 3 1 7 5 rfl a u r x d))
  (fun v=>w e s 0 3 1 8 5 rfl a u q v d)))
  (fun t=>b e 4 7 (fun u=>b e 4 8 (fun v=>w e s 0 2 8 4 7 rfl z o v u g)
  (fun v=>b e 5 8 (fun x=>b e 1 5 (fun y=>w e s 1 4 2 8 5 rfl p n o x y)
  (fun y=>w e s 0 3 7 1 5 rfl a t r y d))
  (fun x=>w e s 0 5 8 4 6 rfl d x v m c)))
  (fun u=>w e s 0 3 7 4 6 rfl a t u m c)))))
  (fun p=>b e 1 5 (fun q=>b e 5 8 (fun r=>b e 5 7 (fun t=>w e s 0 2 8 5 7 rfl z o r t g)
  (fun t=>b e 4 7 (fun u=>b e 2 7 (fun v=>b e 3 7 (fun x=>w e s 2 7 3 5 8 rfl v x l r o)
  (fun x=>b e 1 7 (fun y=>w e s 1 5 8 2 7 rfl q r o v y)
  (fun y=>b e 1 6 (fun A=>b e 3 8 (fun B=>w e s 1 5 8 3 6 rfl q r B j A)
  (fun B=>b e 4 8 (fun C=>w e s 0 2 8 4 7 rfl z o C u g)
  (fun C=>w e s 0 3 8 4 6 rfl a B C m c)))
  (fun A=>w e s 0 3 7 1 6 rfl a x y A c))))
  (fun v=>w e s 0 5 7 2 6 rfl d t v i c))
  (fun u=>w e s 0 5 7 4 6 rfl d t u m c)))
  (fun r=>b e 4 8 (fun t=>b e 2 7 (fun u=>w e s 0 4 8 2 7 rfl f t o u g)
  (fun u=>b e 1 7 (fun v=>b e 5 7 (fun x=>b e 1 6 (fun y=>w e s 1 6 3 5 7 rfl y j l x v)
  (fun y=>b e 1 8 (fun A=>w e s 0 2 8 1 7 rfl z o A v g)
  (fun A=>w e s 0 5 8 1 6 rfl d r A y c)))
  (fun x=>w e s 0 5 7 2 6 rfl d x u i c))
  (fun v=>w e s 1 4 6 2 7 rfl p m i u v)))
  (fun t=>w e s 0 5 8 4 6 rfl d r t m c)))
  (fun q=>w e s 0 5 1 4 6 rfl d q p m c)))
  (fun o=>b e 5 8 (fun p=>b e 6 8 (fun q=>b e 5 7 (fun r=>b e 3 7 (fun t=>w e s 3 6 8 5 7 rfl j q p r t)
  (fun t=>b e 4 8 (fun u=>w e s 0 4 8 5 7 rfl f u p r g)
  (fun u=>b e 1 4 (fun v=>b e 1 5 (fun x=>w e s 0 4 1 5 7 rfl f v x r g)
  (fun x=>b e 1 7 (fun y=>w e s 0 2 4 1 7 rfl z n v y g)
  (fun y=>w e s 0 3 7 1 5 rfl a t y x d)))
  (fun v=>b e 1 6 (fun x=>b e 1 8 (fun y=>w e s 1 6 3 5 8 rfl x j l p y)
  (fun y=>w e s 1 4 6 2 8 rfl v m i o y))
  (fun x=>w e s 1 4 8 2 6 rfl v u o i x)))))
  (fun r=>b e 1 4 (fun t=>b e 1 7 (fun u=>w e s 0 2 4 1 7 rfl z n t u g)
  (fun u=>b e 1 8 (fun v=>b e 1 6 (fun x=>w e s 1 6 3 5 8 rfl x j l p v)
  (fun x=>w e s 0 5 7 1 6 rfl d r u x c))
  (fun v=>w e s 1 7 5 2 8 rfl u r h o v)))
  (fun t=>b e 1 8 (fun u=>b e 1 6 (fun v=>w e s 1 6 3 5 8 rfl v j l p u)
  (fun v=>b e 1 7 (fun x=>b e 4 8 (fun y=>w e s 0 4 8 1 7 rfl f y u x g)
  (fun y=>w e s 1 4 8 2 6 rfl t y o i v))
  (fun x=>w e s 0 5 7 1 6 rfl d r x v c)))
  (fun u=>w e s 1 4 6 2 8 rfl t m i o u))))
  (fun q=>w e s 0 5 2 8 6 rfl d h o q c))
  (fun p=>w e s 0 5 8 2 6 rfl d p o i c)))
  (fun n=>w e s 0 5 2 4 6 rfl d h n m c)))
  (fun l=>w e s 0 3 5 2 6 rfl a l h i c))
  (fun j=>w e s 0 3 6 2 5 rfl a j i h d))))
  (fun g=>b e 5 8 (fun h=>b e 2 5 (fun i=>b e 4 8 (fun j=>w e s 0 2 5 8 4 rfl z i h j f)
  (fun j=>b e 1 5 (fun l=>b e 1 4 (fun m=>w e s 0 2 5 1 4 rfl z i l m f)
  (fun m=>b e 3 8 (fun n=>b e 1 3 (fun o=>b e 2 8 (fun p=>w e s 1 3 8 2 5 rfl o n p i l)
  (fun p=>b e 1 6 (fun q=>b e 3 6 (fun r=>w e s 1 5 8 3 6 rfl l h n r q)
  (fun r=>b e 2 7 (fun t=>b e 3 7 (fun u=>w e s 1 3 7 2 5 rfl o u t i l)
  (fun u=>b e 5 7 (fun v=>b e 2 6 (fun x=>w e s 1 5 7 2 6 rfl l v t x q)
  (fun x=>b e 1 7 (fun y=>w e s 1 3 8 5 7 rfl o n h v y)
  (fun y=>b e 4 6 (fun A=>b e 4 7 (fun B=>w e s 0 2 5 7 4 rfl z i v B f)
  (fun B=>b e 2 4 (fun C=>w e s 1 5 2 4 6 rfl l i C A q)
  (fun C=>w e s 0 6 2 4 7 rfl c x C B g)))
  (fun A=>w e s 0 6 4 1 7 rfl c A m y g))))
  (fun v=>w e s 0 5 7 3 6 rfl d v u r c)))
  (fun t=>b e 1 7 (fun u=>b e 3 7 (fun v=>w e s 1 5 8 3 7 rfl l h n v u)
  (fun v=>b e 5 7 (fun x=>w e s 1 3 8 5 7 rfl o n h x u)
  (fun x=>w e s 0 5 7 3 6 rfl d x v r c)))
  (fun u=>w e s 1 4 8 2 7 rfl m j p t u))))
  (fun q=>b e 2 6 (fun r=>b e 3 6 (fun t=>w e s 1 3 6 2 5 rfl o t r i l)
  (fun t=>b e 4 7 (fun u=>b e 1 7 (fun v=>b e 3 7 (fun x=>w e s 1 5 8 3 7 rfl l h n x v)
  (fun x=>b e 5 7 (fun y=>w e s 0 2 5 7 4 rfl z i y u f)
  (fun y=>w e s 0 5 7 3 6 rfl d y x t c)))
  (fun v=>w e s 0 3 6 1 7 rfl a t q v g))
  (fun u=>w e s 0 6 1 4 7 rfl c q m u g)))
  (fun r=>w e s 1 4 8 2 6 rfl m j p r q))))
  (fun o=>b e 4 7 (fun p=>b e 5 7 (fun q=>w e s 0 2 5 7 4 rfl z i q p f)
  (fun q=>b e 1 7 (fun r=>b e 3 7 (fun t=>w e s 1 5 8 3 7 rfl l h n t r)
  (fun t=>b e 1 6 (fun u=>b e 3 6 (fun v=>w e s 1 5 8 3 6 rfl l h n v u)
  (fun v=>w e s 0 5 7 3 6 rfl d q t v c))
  (fun u=>w e s 0 6 1 3 7 rfl c u o t g)))
  (fun r=>w e s 0 3 1 7 5 rfl a o r q d)))
  (fun p=>w e s 0 3 1 4 7 rfl a o m p g)))
  (fun n=>b e 4 7 (fun o=>b e 4 6 (fun p=>b e 5 7 (fun q=>w e s 0 2 5 7 4 rfl z i q o f)
  (fun q=>b e 1 7 (fun r=>b e 2 4 (fun t=>w e s 1 5 2 4 7 rfl l i t o r)
  (fun t=>b e 2 7 (fun u=>b e 2 8 (fun v=>w e s 1 5 8 2 7 rfl l h v u r)
  (fun v=>b e 1 3 (fun x=>b e 3 7 (fun y=>w e s 1 3 7 2 5 rfl x y u i l)
  (fun y=>b e 3 6 (fun A=>w e s 1 3 6 4 7 rfl x A p o r)
  (fun A=>w e s 0 5 7 3 6 rfl d q y A c)))
  (fun x=>w e s 1 3 8 2 4 rfl x n v t m)))
  (fun u=>b e 2 6 (fun v=>b e 2 8 (fun x=>b e 1 6 (fun y=>w e s 1 5 8 2 6 rfl l h x v y)
  (fun y=>b e 3 6 (fun A=>b e 3 5 (fun B=>w e s 2 6 3 5 8 rfl v A B h x)
  (fun B=>b e 1 3 (fun C=>w e s 1 3 6 2 5 rfl C A v i l)
  (fun C=>w e s 0 5 3 1 6 rfl d B C y c)))
  (fun A=>w e s 1 4 8 3 6 rfl m j n A y)))
  (fun x=>w e s 0 3 8 2 7 rfl a n x u g))
  (fun v=>w e s 0 5 7 2 6 rfl d q u v c))))
  (fun r=>b e 3 7 (fun t=>b e 1 6 (fun u=>b e 1 3 (fun v=>w e s 1 3 7 4 6 rfl v t o p u)
  (fun v=>w e s 0 3 1 7 5 rfl a v r q d))
  (fun u=>w e s 0 5 7 1 6 rfl d q r u c))
  (fun t=>w e s 1 4 8 3 7 rfl m j n t r))))
  (fun p=>w e s 0 3 8 4 6 rfl a n j p c))
  (fun o=>w e s 0 3 8 4 7 rfl a n j o g))))
  (fun l=>b e 4 7 (fun m=>b e 5 7 (fun n=>w e s 0 2 5 7 4 rfl z i n m f)
  (fun n=>b e 1 6 (fun o=>b e 1 3 (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>b e 3 5 (fun t=>w e s 1 3 5 2 7 rfl p t i q r)
  (fun t=>b e 3 6 (fun u=>b e 4 6 (fun v=>w e s 1 3 6 4 7 rfl p u v m r)
  (fun v=>b e 1 4 (fun x=>w e s 0 2 7 1 4 rfl z q r x f)
  (fun x=>w e s 0 5 1 4 6 rfl d l x v c)))
  (fun u=>w e s 0 6 3 5 7 rfl c u t n g)))
  (fun r=>b e 3 7 (fun t=>b e 3 8 (fun u=>w e s 2 5 8 3 7 rfl i h u t q)
  (fun u=>b e 4 6 (fun v=>w e s 1 3 7 4 6 rfl p t m v o)
  (fun v=>w e s 0 3 8 4 6 rfl a u j v c)))
  (fun t=>w e s 0 3 7 1 5 rfl a t r l d)))
  (fun q=>b e 2 6 (fun r=>b e 1 8 (fun t=>w e s 1 6 2 5 8 rfl o r i h t)
  (fun t=>b e 2 8 (fun u=>b e 3 8 (fun v=>w e s 1 3 8 2 6 rfl p v u r o)
  (fun v=>w e s 0 3 8 1 5 rfl a v t l d))
  (fun u=>w e s 1 5 7 2 8 rfl l n q u t)))
  (fun r=>w e s 0 5 7 2 6 rfl d n q r c)))
  (fun p=>w e s 0 3 1 5 7 rfl a p l n g))
  (fun o=>w e s 0 6 1 5 7 rfl c o l n g)))
  (fun m=>b e 6 8 (fun n=>b e 1 4 (fun o=>b e 3 8 (fun p=>b e 5 7 (fun q=>b e 1 7 (fun r=>b e 1 6 (fun t=>w e s 1 6 8 5 7 rfl t n h q r)
  (fun t=>b e 2 4 (fun u=>w e s 1 4 2 5 7 rfl o u i q r)
  (fun u=>b e 2 6 (fun v=>b e 3 6 (fun x=>w e s 2 5 8 3 6 rfl i h p x v)
  (fun x=>w e s 0 3 6 1 5 rfl a x t l d))
  (fun v=>w e s 0 6 2 4 7 rfl c v u m g))))
  (fun r=>b e 3 7 (fun t=>b e 3 6 (fun u=>w e s 3 6 8 5 7 rfl u n h q t)
  (fun u=>b e 1 3 (fun v=>b e 4 6 (fun x=>w e s 1 3 8 6 4 rfl v p n x o)
  (fun x=>w e s 0 3 6 4 7 rfl a u x m g))
  (fun v=>w e s 0 5 1 3 6 rfl d l v u c)))
  (fun t=>w e s 0 3 7 1 5 rfl a t r l d)))
  (fun q=>b e 1 8 (fun r=>b e 2 4 (fun t=>w e s 1 4 2 5 8 rfl o t i h r)
  (fun t=>b e 2 6 (fun u=>b e 3 6 (fun v=>w e s 2 5 8 3 6 rfl i h p v u)
  (fun v=>b e 3 5 (fun x=>w e s 2 5 3 8 6 rfl i x p n u)
  (fun x=>w e s 0 6 3 5 7 rfl c v x q g)))
  (fun u=>w e s 0 6 2 4 7 rfl c u t m g)))
  (fun r=>w e s 1 5 7 4 8 rfl l q m j r)))
  (fun p=>w e s 0 3 8 4 7 rfl a p j m g))
  (fun o=>w e s 0 5 1 4 7 rfl d l o m g))
  (fun n=>w e s 0 6 8 4 7 rfl c n j m g)))))
  (fun i=>b e 1 5 (fun j=>b e 2 6 (fun l=>b e 1 6 (fun m=>b e 2 8 (fun n=>w e s 1 5 8 2 6 rfl j h n l m)
  (fun n=>b e 6 8 (fun o=>b e 3 8 (fun p=>b e 3 6 (fun q=>w e s 1 5 8 3 6 rfl j h p q m)
  (fun q=>b e 3 5 (fun r=>w e s 1 5 3 8 6 rfl j r p o m)
  (fun r=>b e 5 7 (fun t=>b e 2 7 (fun u=>w e s 1 5 7 2 6 rfl j t u l m)
  (fun u=>w e s 0 3 5 2 7 rfl a r i u g))
  (fun t=>w e s 0 6 3 5 7 rfl c q r t g))))
  (fun p=>w e s 0 3 8 2 5 rfl a p n i d))
  (fun o=>w e s 0 5 2 8 6 rfl d i n o c)))
  (fun m=>b e 1 7 (fun n=>b e 2 8 (fun o=>b e 2 7 (fun p=>w e s 1 5 8 2 7 rfl j h o p n)
  (fun p=>b e 3 7 (fun q=>b e 3 8 (fun r=>w e s 1 5 8 3 7 rfl j h r q n)
  (fun r=>b e 1 8 (fun t=>b e 3 5 (fun u=>w e s 1 7 3 5 8 rfl n q u h t)
  (fun u=>w e s 0 3 5 2 7 rfl a u i p g))
  (fun t=>w e s 0 3 8 1 6 rfl a r t m c)))
  (fun q=>w e s 0 3 7 2 5 rfl a q p i d)))
  (fun o=>b e 6 8 (fun p=>b e 3 8 (fun q=>b e 3 7 (fun r=>w e s 1 5 8 3 7 rfl j h q r n)
  (fun r=>b e 1 3 (fun t=>b e 5 7 (fun u=>w e s 1 3 8 5 7 rfl t q h u n)
  (fun u=>b e 3 6 (fun v=>w e s 1 3 6 8 5 rfl t v p h j)
  (fun v=>w e s 0 5 7 3 6 rfl d u r v c)))
  (fun t=>w e s 0 6 1 3 7 rfl c m t r g)))
  (fun q=>w e s 0 3 8 2 5 rfl a q o i d))
  (fun p=>w e s 0 5 2 8 6 rfl d i o p c)))
  (fun n=>b e 5 7 (fun o=>b e 3 7 (fun p=>b e 3 6 (fun q=>b e 6 8 (fun r=>w e s 3 6 8 5 7 rfl q r h o p)
  (fun r=>b e 1 8 (fun t=>b e 3 8 (fun u=>w e s 1 5 7 3 8 rfl j o p u t)
  (fun u=>b e 1 3 (fun v=>w e s 1 3 7 5 8 rfl v p o h t)
  (fun v=>b e 3 5 (fun x=>b e 2 8 (fun y=>w e s 2 6 3 5 8 rfl l q x h y)
  (fun y=>w e s 0 3 8 2 5 rfl a u y i d))
  (fun x=>w e s 0 5 3 1 6 rfl d x v m c))))
  (fun t=>w e s 0 6 8 1 7 rfl c r t n g)))
  (fun q=>w e s 0 3 6 1 7 rfl a q m n g))
  (fun p=>w e s 0 3 7 1 6 rfl a p n m c))
  (fun o=>w e s 0 5 7 1 6 rfl d o n m c))))
  (fun l=>b e 5 7 (fun m=>b e 3 6 (fun n=>b e 3 5 (fun o=>b e 4 7 (fun p=>b e 4 6 (fun q=>w e s 3 5 7 4 6 rfl o m p q n)
  (fun q=>b e 2 4 (fun r=>b e 2 8 (fun t=>w e s 2 4 7 5 8 rfl r p m h t)
  (fun t=>b e 6 8 (fun u=>b e 3 7 (fun v=>w e s 3 6 8 5 7 rfl n u h m v)
  (fun v=>b e 1 8 (fun x=>w e s 1 5 3 6 8 rfl j o n u x)
  (fun x=>b e 1 4 (fun y=>b e 2 7 (fun A=>w e s 1 4 2 7 5 rfl y r A m j)
  (fun A=>w e s 0 3 7 2 5 rfl a v A i d))
  (fun y=>w e s 1 4 6 2 8 rfl y q l t x))))
  (fun u=>w e s 0 5 2 8 6 rfl d i t u c)))
  (fun r=>w e s 0 5 2 4 6 rfl d i r q c)))
  (fun p=>b e 2 4 (fun q=>b e 3 8 (fun r=>b e 1 6 (fun t=>w e s 1 5 8 3 6 rfl j h r n t)
  (fun t=>b e 1 4 (fun u=>b e 2 8 (fun v=>w e s 1 4 2 8 5 rfl u q v h j)
  (fun v=>b e 2 7 (fun x=>w e s 1 4 2 7 5 rfl u q x m j)
  (fun x=>b e 6 8 (fun y=>b e 3 7 (fun A=>w e s 3 6 8 5 7 rfl n y h m A)
  (fun A=>w e s 0 3 7 2 5 rfl a A x i d))
  (fun y=>w e s 0 5 2 8 6 rfl d i v y c))))
  (fun u=>w e s 0 6 1 4 7 rfl c t u p g)))
  (fun r=>b e 2 8 (fun t=>b e 1 4 (fun u=>w e s 1 4 2 8 5 rfl u q t h j)
  (fun u=>b e 1 6 (fun v=>b e 1 8 (fun x=>w e s 1 6 3 5 8 rfl v n o h x)
  (fun x=>b e 1 7 (fun y=>w e s 1 6 3 5 7 rfl v n o m y)
  (fun y=>w e s 0 3 8 1 7 rfl a r x y g)))
  (fun v=>w e s 0 6 1 4 7 rfl c v u p g)))
  (fun t=>w e s 0 3 8 2 5 rfl a r t i d)))
  (fun q=>w e s 0 5 2 4 7 rfl d i q p g)))
  (fun o=>w e s 0 3 5 2 6 rfl a o i l c))
  (fun n=>w e s 0 3 6 2 5 rfl a n l i d))
  (fun m=>w e s 0 6 2 5 7 rfl c l i m g)))
  (fun j=>b e 5 7 (fun l=>b e 3 5 (fun m=>b e 4 7 (fun n=>b e 3 7 (fun o=>b e 4 8 (fun p=>w e s 3 5 8 4 7 rfl m h p n o)
  (fun p=>b e 1 8 (fun q=>b e 1 4 (fun r=>w e s 1 4 7 5 8 rfl r n l h q)
  (fun r=>b e 1 3 (fun t=>w e s 1 3 7 5 8 rfl t o l h q)
  (fun t=>b e 4 6 (fun u=>b e 3 6 (fun v=>w e s 3 5 7 4 6 rfl m l n u v)
  (fun v=>w e s 0 5 1 3 6 rfl d j t v c))
  (fun u=>w e s 0 3 1 4 6 rfl a t r u c))))
  (fun q=>b e 2 4 (fun r=>b e 2 8 (fun t=>w e s 2 4 7 5 8 rfl r n l h t)
  (fun t=>b e 1 4 (fun u=>b e 1 3 (fun v=>w e s 1 3 5 7 4 rfl v m l n u)
  (fun v=>b e 6 8 (fun x=>b e 3 6 (fun y=>w e s 3 6 8 5 7 rfl y x h l o)
  (fun y=>w e s 0 5 1 3 6 rfl d j v y c))
  (fun x=>w e s 0 3 1 8 6 rfl a v q x c)))
  (fun u=>w e s 1 4 8 2 5 rfl u p t i j)))
  (fun r=>w e s 1 5 2 4 8 rfl j i r p q))))
  (fun o=>b e 1 3 (fun p=>b e 1 4 (fun q=>w e s 1 3 5 7 4 rfl p m l n q)
  (fun q=>b e 4 6 (fun r=>b e 6 8 (fun t=>w e s 4 6 8 5 7 rfl r t h l n)
  (fun t=>b e 3 8 (fun u=>b e 2 8 (fun v=>b e 2 7 (fun x=>w e s 2 7 5 3 8 rfl x l m u v)
  (fun x=>w e s 0 3 7 2 5 rfl a o x i d))
  (fun v=>w e s 0 5 2 8 6 rfl d i v t c))
  (fun u=>w e s 0 6 8 3 7 rfl c t u o g)))
  (fun r=>w e s 0 5 1 4 6 rfl d j q r c)))
  (fun p=>w e s 0 5 1 3 7 rfl d j p o g)))
  (fun n=>b e 1 4 (fun o=>b e 6 8 (fun p=>b e 3 6 (fun q=>b e 3 7 (fun r=>w e s 3 6 8 5 7 rfl q p h l r)
  (fun r=>b e 1 3 (fun t=>b e 4 8 (fun u=>w e s 1 3 5 8 4 rfl t m h u o)
  (fun u=>b e 3 8 (fun v=>b e 4 6 (fun x=>w e s 1 3 8 6 4 rfl t v p x o)
  (fun x=>w e s 0 3 7 4 6 rfl a r n x c))
  (fun v=>w e s 0 3 8 4 7 rfl a v u n g)))
  (fun t=>w e s 0 5 1 3 7 rfl d j t r g)))
  (fun q=>b e 1 3 (fun r=>b e 1 6 (fun t=>w e s 1 3 5 8 6 rfl r m h p t)
  (fun t=>w e s 0 3 6 1 5 rfl a q t j d))
  (fun r=>w e s 0 5 1 3 6 rfl d j r q c)))
  (fun p=>b e 4 8 (fun q=>b e 1 3 (fun r=>w e s 1 3 5 8 4 rfl r m h q o)
  (fun r=>b e 2 8 (fun t=>b e 1 8 (fun u=>w e s 0 2 8 1 4 rfl z t u o f)
  (fun u=>w e s 0 3 1 8 6 rfl a r u p c))
  (fun t=>w e s 0 5 2 8 6 rfl d i t p c)))
  (fun q=>w e s 0 6 8 4 7 rfl c p q n g)))
  (fun o=>w e s 0 5 1 4 7 rfl d j o n g)))
  (fun m=>b e 2 7 (fun n=>b e 2 6 (fun o=>b e 6 8 (fun p=>w e s 2 6 8 5 7 rfl o p h l n)
  (fun p=>b e 3 8 (fun q=>b e 2 8 (fun r=>b e 1 7 (fun t=>b e 1 3 (fun u=>w e s 1 3 8 2 7 rfl u q r n t)
  (fun u=>b e 1 6 (fun v=>b e 1 4 (fun x=>w e s 0 2 6 1 4 rfl z o v x f)
  (fun x=>b e 2 4 (fun y=>b e 4 7 (fun A=>w e s 1 6 2 4 7 rfl v o y A t)
  (fun A=>w e s 0 3 1 4 7 rfl a u x A g))
  (fun y=>w e s 1 3 5 2 4 rfl u m i y x)))
  (fun v=>w e s 0 3 5 1 6 rfl a m j v c)))
  (fun t=>w e s 0 3 5 1 7 rfl a m j t g))
  (fun r=>w e s 0 5 2 8 6 rfl d i r p c))
  (fun q=>w e s 0 5 3 8 6 rfl d m q p c)))
  (fun o=>w e s 0 3 5 2 6 rfl a m i o c))
  (fun n=>w e s 0 3 5 2 7 rfl a m i n g)))
  (fun l=>b e 2 6 (fun m=>b e 1 6 (fun n=>b e 1 3 (fun o=>b e 1 4 (fun p=>w e s 0 2 6 1 4 rfl z m n p f)
  (fun p=>b e 4 7 (fun q=>b e 4 6 (fun r=>b e 3 7 (fun t=>w e s 1 3 7 4 6 rfl o t q r n)
  (fun t=>b e 3 6 (fun u=>b e 1 7 (fun v=>w e s 1 3 6 4 7 rfl o u r q v)
  (fun v=>w e s 0 3 7 1 5 rfl a t v j d))
  (fun u=>w e s 0 5 7 3 6 rfl d l t u c)))
  (fun r=>w e s 0 5 1 4 6 rfl d j p r c))
  (fun q=>w e s 0 5 1 4 7 rfl d j p q g)))
  (fun o=>w e s 0 3 1 5 7 rfl a o j l g))
  (fun n=>w e s 0 6 1 5 7 rfl c n j l g))
  (fun m=>w e s 0 6 2 5 7 rfl c m i l g)))))
  (fun h=>b e 6 8 (fun i=>b e 3 8 (fun j=>b e 1 7 (fun l=>b e 4 7 (fun m=>b e 2 6 (fun n=>b e 4 8 (fun o=>w e s 0 2 6 8 4 rfl z n i o f)
  (fun o=>b e 4 6 (fun p=>b e 3 7 (fun q=>w e s 3 7 4 6 8 rfl q m p i j)
  (fun q=>b e 1 8 (fun r=>w e s 1 7 4 6 8 rfl l m p i r)
  (fun r=>b e 1 6 (fun t=>b e 2 4 (fun u=>w e s 1 6 2 4 7 rfl t n u m l)
  (fun u=>b e 1 3 (fun v=>b e 1 4 (fun x=>w e s 0 2 6 1 4 rfl z n t x f)
  (fun x=>b e 2 5 (fun y=>b e 5 7 (fun A=>w e s 0 2 5 7 4 rfl z y A m f)
  (fun A=>b e 2 8 (fun B=>w e s 0 2 8 6 4 rfl z B i p f)
  (fun B=>b e 1 5 (fun C=>b e 3 6 (fun D=>w e s 1 3 6 2 5 rfl v D n y C)
  (fun D=>w e s 0 5 7 3 6 rfl d A q D c))
  (fun C=>w e s 1 4 2 8 5 rfl x u B h C))))
  (fun y=>w e s 1 4 2 5 8 rfl x u y h r)))
  (fun v=>w e s 0 3 1 8 5 rfl a v r h d)))
  (fun t=>w e s 0 5 8 1 6 rfl d h r t c))))
  (fun p=>w e s 0 5 8 4 6 rfl d h o p c)))
  (fun n=>b e 2 8 (fun o=>b e 4 6 (fun p=>w e s 0 2 8 6 4 rfl z o i p f)
  (fun p=>b e 4 8 (fun q=>b e 1 6 (fun r=>w e s 1 6 8 4 7 rfl r i q m l)
  (fun r=>b e 1 3 (fun t=>w e s 1 3 8 4 7 rfl t j q m l)
  (fun t=>b e 3 7 (fun u=>b e 1 4 (fun v=>w e s 1 4 8 3 7 rfl v q j u l)
  (fun v=>w e s 0 3 1 4 6 rfl a t v p c))
  (fun u=>w e s 0 6 1 3 7 rfl c r t u g))))
  (fun q=>w e s 0 5 8 4 6 rfl d h q p c)))
  (fun o=>w e s 0 5 8 2 6 rfl d h o n c)))
  (fun m=>b e 4 8 (fun n=>b e 2 6 (fun o=>w e s 0 2 6 8 4 rfl z o i n f)
  (fun o=>b e 2 8 (fun p=>b e 4 6 (fun q=>w e s 0 2 8 6 4 rfl z p i q f)
  (fun q=>b e 5 7 (fun r=>b e 3 7 (fun t=>b e 2 5 (fun u=>w e s 2 5 7 3 8 rfl u r t j p)
  (fun u=>b e 1 6 (fun v=>w e s 1 6 8 3 7 rfl v i j t l)
  (fun v=>b e 1 8 (fun x=>b e 3 5 (fun y=>w e s 1 7 5 3 8 rfl l r y j x)
  (fun y=>w e s 0 3 5 2 6 rfl a y u o c))
  (fun x=>w e s 0 5 8 1 6 rfl d h x v c))))
  (fun t=>w e s 0 3 7 4 6 rfl a t m q c))
  (fun r=>w e s 0 5 7 4 6 rfl d r m q c)))
  (fun p=>w e s 0 5 8 2 6 rfl d h p o c)))
  (fun n=>w e s 0 5 8 4 7 rfl d h n m g)))
  (fun l=>b e 1 8 (fun m=>b e 1 5 (fun n=>b e 2 6 (fun o=>b e 2 5 (fun p=>w e s 1 5 2 6 8 rfl n p o i m)
  (fun p=>b e 4 8 (fun q=>w e s 0 2 6 8 4 rfl z o i q f)
  (fun q=>b e 4 7 (fun r=>b e 4 6 (fun t=>b e 3 7 (fun u=>w e s 3 7 4 6 8 rfl u r t i j)
  (fun u=>b e 2 7 (fun v=>b e 1 6 (fun x=>b e 5 7 (fun y=>w e s 1 5 7 2 6 rfl n y v o x)
  (fun y=>b e 1 4 (fun A=>w e s 0 2 6 1 4 rfl z o x A f)
  (fun A=>w e s 1 4 8 5 7 rfl A q h y l)))
  (fun x=>w e s 0 3 7 1 6 rfl a u l x c))
  (fun v=>w e s 0 3 7 2 5 rfl a u v p d)))
  (fun t=>w e s 0 5 8 4 6 rfl d h q t c))
  (fun r=>w e s 0 5 8 4 7 rfl d h q r g))))
  (fun o=>b e 2 8 (fun p=>b e 4 6 (fun q=>w e s 0 2 8 6 4 rfl z p i q f)
  (fun q=>b e 1 4 (fun r=>w e s 0 2 8 1 4 rfl z p m r f)
  (fun r=>w e s 0 6 4 1 7 rfl c q r l g)))
  (fun p=>w e s 0 5 8 2 6 rfl d h p o c)))
  (fun n=>b e 3 7 (fun o=>b e 4 7 (fun p=>b e 4 6 (fun q=>w e s 3 7 4 6 8 rfl o p q i j)
  (fun q=>b e 1 4 (fun r=>w e s 1 4 7 3 8 rfl r p o j m)
  (fun r=>w e s 0 5 1 4 6 rfl d n r q c)))
  (fun p=>b e 4 8 (fun q=>b e 1 4 (fun r=>b e 2 8 (fun t=>w e s 0 2 8 1 4 rfl z t m r f)
  (fun t=>b e 2 6 (fun u=>w e s 0 2 6 8 4 rfl z u i q f)
  (fun u=>w e s 0 5 8 2 6 rfl d h t u c)))
  (fun r=>w e s 0 5 1 4 7 rfl d n r p g))
  (fun q=>w e s 0 5 8 4 7 rfl d h q p g)))
  (fun o=>w e s 0 3 7 1 5 rfl a o l n d)))
  (fun m=>w e s 0 5 8 1 7 rfl d h m l g)))
  (fun j=>b e 3 7 (fun l=>b e 3 6 (fun m=>b e 5 7 (fun n=>b e 2 8 (fun o=>b e 4 6 (fun p=>w e s 0 2 8 6 4 rfl z o i p f)
  (fun p=>b e 4 8 (fun q=>b e 4 7 (fun r=>w e s 3 6 8 4 7 rfl m i q r l)
  (fun r=>b e 1 4 (fun t=>b e 1 3 (fun u=>w e s 1 3 6 8 4 rfl u m i q t)
  (fun u=>b e 1 8 (fun v=>w e s 0 2 8 1 4 rfl z o v t f)
  (fun v=>w e s 0 3 1 8 5 rfl a u v h d)))
  (fun t=>b e 1 6 (fun u=>b e 1 5 (fun v=>w e s 1 5 7 3 6 rfl v n l m u)
  (fun v=>w e s 0 5 1 4 6 rfl d v t p c))
  (fun u=>w e s 0 6 1 4 7 rfl c u t r g))))
  (fun q=>w e s 0 3 8 4 6 rfl a j q p c)))
  (fun o=>b e 2 6 (fun p=>b e 2 5 (fun q=>w e s 2 5 7 3 6 rfl q n l m p)
  (fun q=>w e s 0 3 8 2 5 rfl a j o q d))
  (fun p=>w e s 0 3 8 2 6 rfl a j o p c)))
  (fun n=>w e s 0 3 8 5 7 rfl a j h n g))
  (fun m=>w e s 0 5 8 3 6 rfl d h j m c))
  (fun l=>w e s 0 5 8 3 7 rfl d h j l g)))
  (fun i=>b e 5 7 (fun j=>b e 3 6 (fun l=>b e 3 5 (fun m=>b e 4 7 (fun n=>b e 4 6 (fun o=>w e s 3 5 7 4 6 rfl m j n o l)
  (fun o=>b e 4 8 (fun p=>b e 3 8 (fun q=>w e s 3 5 7 4 8 rfl m j n p q)
  (fun q=>b e 2 5 (fun r=>w e s 0 2 5 7 4 rfl z r j n f)
  (fun r=>b e 2 8 (fun t=>b e 1 8 (fun u=>b e 1 5 (fun v=>w e s 1 5 7 4 8 rfl v j n p u)
  (fun v=>b e 1 4 (fun x=>w e s 0 2 8 1 4 rfl z t u x f)
  (fun x=>w e s 0 5 1 4 6 rfl d v x o c)))
  (fun u=>b e 1 6 (fun v=>b e 1 7 (fun x=>w e s 1 6 3 5 7 rfl v l m j x)
  (fun x=>w e s 0 3 8 1 7 rfl a q u x g))
  (fun v=>w e s 0 3 8 1 6 rfl a q u v c)))
  (fun t=>w e s 0 3 8 2 5 rfl a q t r d))))
  (fun p=>w e s 0 5 8 4 6 rfl d h p o c)))
  (fun n=>b e 4 8 (fun o=>b e 1 8 (fun p=>b e 1 4 (fun q=>b e 2 8 (fun r=>w e s 0 2 8 1 4 rfl z r p q f)
  (fun r=>b e 2 7 (fun t=>b e 2 6 (fun u=>w e s 2 6 3 5 7 rfl u l m j t)
  (fun u=>w e s 0 5 8 2 6 rfl d h r u c))
  (fun t=>w e s 0 5 8 2 7 rfl d h r t g)))
  (fun q=>b e 1 6 (fun r=>b e 1 7 (fun t=>w e s 1 6 3 5 7 rfl r l m j t)
  (fun t=>b e 4 6 (fun u=>b e 1 3 (fun v=>w e s 1 3 6 4 8 rfl v l u o p)
  (fun v=>w e s 0 3 1 4 7 rfl a v q n g))
  (fun u=>w e s 0 6 4 1 7 rfl c u q t g)))
  (fun r=>w e s 0 6 1 4 7 rfl c r q n g)))
  (fun p=>b e 1 7 (fun q=>b e 1 6 (fun r=>w e s 1 6 3 5 7 rfl r l m j q)
  (fun r=>w e s 0 5 8 1 6 rfl d h p r c))
  (fun q=>w e s 0 5 8 1 7 rfl d h p q g)))
  (fun o=>w e s 0 5 8 4 7 rfl d h o n g)))
  (fun m=>w e s 0 3 5 8 6 rfl a m h i c))
  (fun l=>w e s 0 3 6 8 5 rfl a l i h d))
  (fun j=>w e s 0 6 8 5 7 rfl c i h j g)))))
  (fun f=>b e 0 7 (fun g=>b e 3 6 (fun h=>b e 2 6 (fun i=>b e 3 7 (fun j=>w e s 0 2 6 3 7 rfl z i h j g)
  (fun j=>b e 1 7 (fun l=>b e 1 6 (fun m=>w e s 0 2 6 1 7 rfl z i m l g)
  (fun m=>b e 1 8 (fun n=>b e 2 8 (fun o=>w e s 0 2 8 1 7 rfl z o n l g)
  (fun o=>b e 4 6 (fun p=>b e 4 7 (fun q=>w e s 0 2 6 4 7 rfl z i p q g)
  (fun q=>b e 3 5 (fun r=>b e 2 5 (fun t=>b e 2 4 (fun u=>w e s 2 4 6 3 5 rfl u p h r t)
  (fun u=>b e 3 8 (fun v=>b e 5 8 (fun x=>w e s 2 5 8 3 6 rfl t x v h i)
  (fun x=>w e s 0 4 2 8 5 rfl f u o x d))
  (fun v=>w e s 0 3 8 2 4 rfl a v o u f)))
  (fun t=>b e 6 8 (fun u=>b e 2 7 (fun v=>w e s 1 7 2 6 8 rfl l v i u n)
  (fun v=>w e s 0 3 7 2 5 rfl a j v t d))
  (fun u=>w e s 0 5 2 8 6 rfl d t o u c)))
  (fun r=>w e s 0 4 7 3 5 rfl f q j r d)))
  (fun p=>b e 1 5 (fun q=>b e 1 3 (fun r=>b e 2 7 (fun t=>w e s 1 3 6 2 7 rfl r h i t l)
  (fun t=>b e 2 5 (fun u=>w e s 0 2 5 1 7 rfl z u q l g)
  (fun u=>w e s 0 3 7 2 5 rfl a j t u d)))
  (fun r=>w e s 0 3 1 6 4 rfl a r m p f))
  (fun q=>w e s 0 4 6 1 5 rfl f p m q d))))
  (fun n=>b e 5 8 (fun o=>b e 4 8 (fun p=>b e 3 8 (fun q=>b e 2 5 (fun r=>w e s 2 5 8 3 6 rfl r o q h i)
  (fun r=>b e 2 4 (fun t=>w e s 2 4 8 3 6 rfl t p q h i)
  (fun t=>b e 4 6 (fun u=>b e 3 5 (fun v=>w e s 3 5 8 4 6 rfl v o p u h)
  (fun v=>w e s 0 3 5 2 4 rfl a v r t f))
  (fun u=>w e s 0 5 2 4 6 rfl d r t u c))))
  (fun q=>w e s 0 3 8 1 6 rfl a q n m c))
  (fun p=>w e s 0 4 8 1 6 rfl f p n m c))
  (fun o=>w e s 0 5 8 1 6 rfl d o n m c))))
  (fun l=>b e 1 6 (fun m=>b e 1 5 (fun n=>b e 1 4 (fun o=>b e 2 5 (fun p=>b e 4 6 (fun q=>w e s 1 4 6 2 5 rfl o q i p n)
  (fun q=>b e 1 3 (fun r=>w e s 1 3 6 2 5 rfl r h i p n)
  (fun r=>b e 4 7 (fun t=>b e 2 7 (fun u=>w e s 1 4 7 2 5 rfl o t u p n)
  (fun u=>b e 5 7 (fun v=>b e 5 8 (fun x=>b e 3 8 (fun y=>w e s 1 5 8 3 6 rfl n x y h m)
  (fun y=>b e 2 8 (fun A=>w e s 0 2 8 5 7 rfl z A x v g)
  (fun A=>w e s 1 3 8 2 7 rfl r y A u l)))
  (fun x=>b e 4 8 (fun y=>b e 2 8 (fun A=>w e s 0 2 8 4 7 rfl z A y t g)
  (fun A=>b e 3 5 (fun B=>b e 3 8 (fun C=>w e s 1 4 8 3 5 rfl o y C B n)
  (fun C=>w e s 1 3 8 2 7 rfl r C A u l))
  (fun B=>w e s 2 7 3 5 8 rfl u j B x A)))
  (fun y=>w e s 0 5 8 4 6 rfl d x y q c)))
  (fun v=>w e s 0 3 1 7 5 rfl a r l v d)))
  (fun t=>w e s 0 3 1 7 4 rfl a r l t f))))
  (fun p=>b e 2 7 (fun q=>b e 5 7 (fun r=>w e s 1 5 7 2 6 rfl n r q i m)
  (fun r=>b e 4 7 (fun t=>w e s 1 4 7 2 6 rfl o t q i m)
  (fun t=>b e 4 6 (fun u=>b e 3 5 (fun v=>w e s 1 4 6 3 5 rfl o u h v n)
  (fun v=>w e s 0 3 5 7 4 rfl a v r t f))
  (fun u=>w e s 0 3 7 4 6 rfl a j t u c))))
  (fun q=>w e s 0 3 7 2 5 rfl a j q p d)))
  (fun o=>w e s 0 3 7 1 4 rfl a j l o f))
  (fun n=>w e s 0 3 7 1 5 rfl a j l n d))
  (fun m=>w e s 0 3 7 1 6 rfl a j l m c))))
  (fun i=>b e 2 8 (fun j=>b e 1 8 (fun l=>b e 1 7 (fun m=>w e s 0 2 8 1 7 rfl z j l m g)
  (fun m=>b e 4 7 (fun n=>b e 4 8 (fun o=>w e s 0 2 8 4 7 rfl z j o n g)
  (fun o=>b e 3 7 (fun p=>b e 3 8 (fun q=>w e s 0 2 8 3 7 rfl z j q p g)
  (fun q=>b e 3 5 (fun r=>b e 4 6 (fun t=>b e 5 7 (fun u=>w e s 3 5 7 4 6 rfl r u n t h)
  (fun u=>b e 2 7 (fun v=>b e 1 4 (fun x=>w e s 1 4 7 2 8 rfl x n v j l)
  (fun x=>w e s 0 4 1 7 5 rfl f x m u d))
  (fun v=>w e s 0 5 7 2 6 rfl d u v i c)))
  (fun t=>w e s 0 3 8 4 6 rfl a q o t c))
  (fun r=>w e s 0 4 8 3 5 rfl f o q r d)))
  (fun p=>b e 2 7 (fun q=>b e 1 4 (fun r=>w e s 1 4 7 2 8 rfl r n q j l)
  (fun r=>w e s 0 3 7 1 4 rfl a p m r f))
  (fun q=>w e s 0 3 7 2 6 rfl a p q i c))))
  (fun n=>b e 2 7 (fun o=>b e 1 5 (fun p=>b e 5 7 (fun q=>w e s 1 5 7 2 8 rfl p q o j l)
  (fun q=>b e 4 6 (fun r=>b e 1 4 (fun t=>b e 3 5 (fun u=>w e s 1 4 6 3 5 rfl t r h u p)
  (fun u=>w e s 0 3 5 7 4 rfl a u q n f))
  (fun t=>w e s 0 4 1 7 5 rfl f t m q d))
  (fun r=>w e s 0 5 7 4 6 rfl d q n r c)))
  (fun p=>w e s 0 4 7 1 5 rfl f n m p d))
  (fun o=>w e s 0 4 7 2 6 rfl f n o i c))))
  (fun l=>b e 1 4 (fun m=>b e 4 8 (fun n=>b e 4 7 (fun o=>w e s 0 2 8 4 7 rfl z j n o g)
  (fun o=>b e 2 7 (fun p=>b e 1 7 (fun q=>w e s 1 4 8 2 7 rfl m n j p q)
  (fun q=>b e 1 6 (fun r=>b e 3 8 (fun t=>w e s 1 4 8 3 6 rfl m n t h r)
  (fun t=>b e 1 5 (fun u=>b e 2 5 (fun v=>w e s 1 4 8 2 5 rfl m n j v u)
  (fun v=>b e 4 6 (fun x=>b e 3 5 (fun y=>w e s 1 4 6 3 5 rfl m x h y u)
  (fun y=>w e s 0 3 5 2 6 rfl a y v i c))
  (fun x=>w e s 0 4 6 2 5 rfl f x i v d)))
  (fun u=>w e s 0 3 8 1 5 rfl a t l u d)))
  (fun r=>w e s 0 4 7 1 6 rfl f o q r c)))
  (fun p=>w e s 0 4 7 2 6 rfl f o p i c)))
  (fun n=>b e 1 6 (fun o=>b e 1 5 (fun p=>b e 3 5 (fun q=>b e 4 6 (fun r=>w e s 1 4 6 3 5 rfl m r h q p)
  (fun r=>b e 5 8 (fun t=>b e 3 8 (fun u=>w e s 1 5 8 3 6 rfl p t u h o)
  (fun u=>w e s 0 3 8 4 6 rfl a u n r c))
  (fun t=>w e s 0 5 8 4 6 rfl d t n r c)))
  (fun q=>b e 3 8 (fun r=>b e 5 8 (fun t=>w e s 1 5 8 3 6 rfl p t r h o)
  (fun t=>w e s 0 3 5 8 4 rfl a q t n f))
  (fun r=>w e s 0 4 8 3 5 rfl f n r q d)))
  (fun p=>w e s 0 4 8 1 5 rfl f n l p d))
  (fun o=>w e s 0 4 8 1 6 rfl f n l o c)))
  (fun m=>b e 5 8 (fun n=>b e 3 8 (fun o=>b e 5 7 (fun p=>w e s 0 2 8 5 7 rfl z j n p g)
  (fun p=>b e 2 7 (fun q=>b e 3 7 (fun r=>w e s 0 2 8 3 7 rfl z j o r g)
  (fun r=>b e 1 7 (fun t=>b e 1 5 (fun u=>w e s 1 5 8 2 7 rfl u n j q t)
  (fun u=>b e 1 3 (fun v=>w e s 1 3 8 2 7 rfl v o j q t)
  (fun v=>b e 3 5 (fun x=>b e 4 6 (fun y=>b e 4 8 (fun A=>w e s 3 5 8 4 6 rfl x n A y h)
  (fun A=>w e s 0 3 1 8 4 rfl a v l A f))
  (fun y=>w e s 0 3 1 4 6 rfl a v m y c))
  (fun x=>w e s 0 3 5 1 4 rfl a x u m f))))
  (fun t=>w e s 0 3 7 1 4 rfl a r t m f)))
  (fun q=>w e s 0 5 7 2 6 rfl d p q i c)))
  (fun o=>w e s 0 3 8 1 4 rfl a o l m f))
  (fun n=>w e s 0 4 1 8 5 rfl f m l n d))))
  (fun j=>b e 5 8 (fun l=>b e 4 8 (fun m=>b e 3 8 (fun n=>b e 1 7 (fun o=>b e 1 4 (fun p=>b e 1 6 (fun q=>w e s 1 4 8 3 6 rfl p m n h q)
  (fun q=>b e 2 4 (fun r=>w e s 0 2 4 1 7 rfl z r p o g)
  (fun r=>b e 6 8 (fun t=>b e 1 3 (fun u=>w e s 1 3 6 8 4 rfl u h t m p)
  (fun u=>b e 3 5 (fun v=>b e 4 6 (fun x=>w e s 3 5 8 4 6 rfl v l m x h)
  (fun x=>w e s 0 3 1 6 4 rfl a u q x f))
  (fun v=>w e s 0 5 3 1 6 rfl d v u q c)))
  (fun t=>w e s 0 4 2 8 6 rfl f r j t c))))
  (fun p=>b e 3 5 (fun q=>b e 4 6 (fun r=>w e s 3 5 8 4 6 rfl q l m r h)
  (fun r=>b e 1 8 (fun t=>b e 3 7 (fun u=>w e s 1 7 3 5 8 rfl o u q l t)
  (fun u=>b e 1 6 (fun v=>w e s 1 6 3 5 8 rfl v h q l t)
  (fun v=>b e 4 7 (fun x=>b e 1 5 (fun y=>w e s 1 5 8 4 7 rfl y l m x o)
  (fun y=>w e s 0 4 6 1 5 rfl f r v y d))
  (fun x=>w e s 0 3 7 4 6 rfl a u x r c))))
  (fun t=>w e s 1 4 6 2 8 rfl p r i j t)))
  (fun q=>b e 1 3 (fun r=>b e 5 7 (fun t=>w e s 1 3 8 5 7 rfl r n l t o)
  (fun t=>b e 4 7 (fun u=>w e s 1 3 8 4 7 rfl r n m u o)
  (fun u=>w e s 0 3 5 7 4 rfl a q t u f)))
  (fun r=>w e s 0 4 1 3 5 rfl f p r q d))))
  (fun o=>b e 4 7 (fun p=>b e 3 7 (fun q=>b e 6 8 (fun r=>w e s 3 6 8 4 7 rfl h r m p q)
  (fun r=>b e 3 5 (fun t=>w e s 3 5 8 4 7 rfl t l m p q)
  (fun t=>b e 2 5 (fun u=>b e 2 7 (fun v=>w e s 2 5 8 3 7 rfl u l n q v)
  (fun v=>b e 1 6 (fun x=>b e 1 5 (fun y=>w e s 1 5 8 3 6 rfl y l n h x)
  (fun y=>b e 1 4 (fun A=>w e s 1 4 7 3 6 rfl A p q h x)
  (fun A=>w e s 0 3 5 1 4 rfl a t y A f)))
  (fun x=>w e s 1 6 8 2 7 rfl x r j v o)))
  (fun u=>w e s 0 3 5 2 6 rfl a t u i c))))
  (fun q=>b e 2 7 (fun r=>b e 2 5 (fun t=>w e s 2 5 8 4 7 rfl t l m p r)
  (fun t=>b e 4 6 (fun u=>b e 3 5 (fun v=>w e s 3 5 8 4 6 rfl v l m u h)
  (fun v=>w e s 0 3 5 2 6 rfl a v t i c))
  (fun u=>w e s 0 4 6 2 5 rfl f u i t d)))
  (fun r=>w e s 0 3 7 2 6 rfl a q r i c)))
  (fun p=>b e 1 6 (fun q=>b e 1 5 (fun r=>w e s 1 5 8 3 6 rfl r l n h q)
  (fun r=>w e s 0 4 7 1 5 rfl f p o r d))
  (fun q=>w e s 0 4 7 1 6 rfl f p o q c))))
  (fun n=>w e s 0 3 8 2 6 rfl a n j i c))
  (fun m=>w e s 0 4 8 2 6 rfl f m j i c))
  (fun l=>w e s 0 5 8 2 6 rfl d l j i c))))
  (fun h=>b e 2 6 (fun i=>b e 1 6 (fun j=>b e 1 7 (fun l=>w e s 0 2 6 1 7 rfl z i j l g)
  (fun l=>b e 4 6 (fun m=>b e 4 7 (fun n=>w e s 0 2 6 4 7 rfl z i m n g)
  (fun n=>b e 3 7 (fun o=>b e 1 5 (fun p=>b e 1 3 (fun q=>b e 2 7 (fun r=>w e s 1 3 7 2 6 rfl q o r i j)
  (fun r=>b e 2 5 (fun t=>b e 2 4 (fun u=>w e s 1 5 2 4 6 rfl p t u m j)
  (fun u=>b e 1 4 (fun v=>w e s 1 4 6 2 5 rfl v m i t p)
  (fun v=>b e 3 5 (fun x=>w e s 0 2 5 3 7 rfl z t x o g)
  (fun x=>b e 5 7 (fun y=>b e 2 8 (fun A=>b e 3 8 (fun B=>w e s 0 2 8 3 7 rfl z A B o g)
  (fun B=>b e 5 8 (fun C=>w e s 0 2 8 5 7 rfl z A C y g)
  (fun C=>w e s 0 5 8 3 6 rfl d C B h c)))
  (fun A=>b e 1 8 (fun B=>b e 5 8 (fun C=>w e s 1 3 7 5 8 rfl q o y C B)
  (fun C=>w e s 0 4 2 8 5 rfl f u A C d))
  (fun B=>w e s 1 4 7 2 8 rfl v n r A B)))
  (fun y=>w e s 0 3 5 7 4 rfl a x y n f)))))
  (fun t=>w e s 0 4 7 2 5 rfl f n r t d)))
  (fun q=>w e s 0 3 1 7 4 rfl a q l n f))
  (fun p=>w e s 0 4 7 1 5 rfl f n l p d))
  (fun o=>w e s 0 4 7 3 6 rfl f n o h c)))
  (fun m=>b e 3 5 (fun n=>b e 3 7 (fun o=>b e 2 5 (fun p=>w e s 0 2 5 3 7 rfl z p n o g)
  (fun p=>b e 1 3 (fun q=>b e 2 7 (fun r=>w e s 1 3 7 2 6 rfl q o r i j)
  (fun r=>b e 4 7 (fun t=>b e 4 8 (fun u=>b e 5 8 (fun v=>w e s 3 5 8 4 7 rfl n v u t o)
  (fun v=>b e 1 8 (fun x=>w e s 1 3 7 4 8 rfl q o t u x)
  (fun x=>w e s 1 7 2 5 8 rfl l r p v x)))
  (fun u=>b e 5 8 (fun v=>b e 6 8 (fun x=>w e s 1 3 5 8 6 rfl q n v x j)
  (fun x=>w e s 0 3 6 8 4 rfl a h x u f))
  (fun v=>w e s 0 5 8 4 6 rfl d v u m c)))
  (fun t=>w e s 0 4 7 2 5 rfl f t r p d)))
  (fun q=>b e 4 7 (fun r=>b e 1 5 (fun t=>b e 1 4 (fun u=>w e s 1 4 7 3 5 rfl u r o n t)
  (fun u=>w e s 0 3 1 4 6 rfl a q u m c))
  (fun t=>w e s 0 5 1 3 6 rfl d t q h c))
  (fun r=>w e s 0 3 1 7 4 rfl a q l r f))))
  (fun o=>b e 1 4 (fun p=>b e 5 7 (fun q=>b e 4 7 (fun r=>b e 2 7 (fun t=>w e s 1 4 7 2 6 rfl p r t i j)
  (fun t=>b e 2 4 (fun u=>b e 1 3 (fun v=>w e s 1 3 5 7 4 rfl v n q r p)
  (fun v=>b e 1 5 (fun x=>b e 2 5 (fun y=>b e 4 8 (fun A=>b e 3 8 (fun B=>w e s 1 4 8 3 5 rfl p A B n x)
  (fun B=>b e 2 8 (fun C=>w e s 0 2 8 4 7 rfl z C A r g)
  (fun C=>w e s 1 3 8 2 7 rfl v B C t l)))
  (fun A=>b e 1 8 (fun B=>b e 5 8 (fun C=>w e s 1 4 2 5 8 rfl p u y C B)
  (fun C=>w e s 0 5 8 4 6 rfl d C A m c))
  (fun B=>w e s 0 3 1 8 4 rfl a v B A f)))
  (fun y=>w e s 0 3 7 2 5 rfl a o t y d))
  (fun x=>w e s 0 3 7 1 5 rfl a o l x d)))
  (fun u=>w e s 0 3 7 2 4 rfl a o t u f)))
  (fun r=>w e s 0 3 7 4 6 rfl a o r m c))
  (fun q=>w e s 0 5 7 3 6 rfl d q o h c))
  (fun p=>w e s 0 3 7 1 4 rfl a o l p f)))
  (fun n=>w e s 0 4 6 3 5 rfl f m h n d))))
  (fun j=>b e 1 5 (fun l=>b e 1 4 (fun m=>b e 4 6 (fun n=>b e 2 5 (fun o=>w e s 1 4 6 2 5 rfl m n i o l)
  (fun o=>b e 4 7 (fun p=>w e s 0 2 6 4 7 rfl z i n p g)
  (fun p=>b e 2 7 (fun q=>b e 1 7 (fun r=>w e s 1 4 6 2 7 rfl m n i q r)
  (fun r=>w e s 0 4 7 1 6 rfl f p r j c))
  (fun q=>w e s 0 4 7 2 5 rfl f p q o d))))
  (fun n=>b e 3 5 (fun o=>b e 1 3 (fun p=>b e 3 7 (fun q=>b e 4 7 (fun r=>w e s 1 4 7 3 5 rfl m r q o l)
  (fun r=>b e 1 7 (fun t=>b e 2 5 (fun u=>w e s 0 2 5 1 7 rfl z u l t g)
  (fun u=>b e 2 4 (fun v=>w e s 0 2 4 1 7 rfl z v m t g)
  (fun v=>w e s 0 5 2 4 6 rfl d u v n c)))
  (fun t=>w e s 0 4 7 1 6 rfl f r t j c)))
  (fun q=>b e 5 7 (fun r=>b e 4 7 (fun t=>w e s 1 3 5 7 4 rfl p o r t m)
  (fun t=>w e s 0 3 7 4 6 rfl a q t n c))
  (fun r=>w e s 0 5 7 3 6 rfl d r q h c)))
  (fun p=>w e s 0 3 1 6 4 rfl a p j n f))
  (fun o=>w e s 0 4 6 3 5 rfl f n h o d)))
  (fun m=>w e s 0 3 6 1 4 rfl a h j m f))
  (fun l=>w e s 0 3 6 1 5 rfl a h j l d)))
  (fun i=>b e 2 5 (fun j=>b e 2 4 (fun l=>b e 1 4 (fun m=>b e 1 7 (fun n=>w e s 0 2 4 1 7 rfl z l m n g)
  (fun n=>b e 5 8 (fun o=>b e 1 8 (fun p=>w e s 1 4 2 5 8 rfl m l j o p)
  (fun p=>b e 1 5 (fun q=>b e 2 8 (fun r=>w e s 1 4 2 8 5 rfl m l r o q)
  (fun r=>b e 1 3 (fun t=>b e 3 5 (fun u=>w e s 1 3 5 2 4 rfl t u j l m)
  (fun u=>b e 4 6 (fun v=>b e 6 8 (fun x=>w e s 1 4 6 8 5 rfl m v x o q)
  (fun x=>b e 3 7 (fun y=>b e 2 7 (fun A=>w e s 1 3 7 2 4 rfl t y A l m)
  (fun A=>w e s 1 7 2 6 8 rfl n A i x p))
  (fun y=>w e s 1 7 3 6 8 rfl n y h x p)))
  (fun v=>w e s 0 4 6 3 5 rfl f v h u d)))
  (fun t=>w e s 1 3 6 2 8 rfl t h i r p)))
  (fun q=>b e 6 8 (fun r=>b e 4 6 (fun t=>w e s 2 4 6 8 5 rfl l t r o j)
  (fun t=>b e 1 3 (fun u=>b e 3 5 (fun v=>w e s 1 3 5 2 4 rfl u v j l m)
  (fun v=>w e s 0 4 6 3 5 rfl f t h v d))
  (fun u=>w e s 0 5 1 3 6 rfl d q u h c)))
  (fun r=>w e s 0 5 1 8 6 rfl d q p r c))))
  (fun o=>b e 3 8 (fun p=>b e 2 8 (fun q=>b e 1 3 (fun r=>w e s 1 3 8 2 4 rfl r p q l m)
  (fun r=>b e 2 7 (fun t=>b e 1 5 (fun u=>b e 4 7 (fun v=>w e s 1 4 7 2 5 rfl m v t j u)
  (fun v=>w e s 0 3 1 7 4 rfl a r n v f))
  (fun u=>w e s 0 5 1 3 6 rfl d u r h c))
  (fun t=>w e s 1 3 6 2 7 rfl r h i t n)))
  (fun q=>w e s 0 5 8 2 6 rfl d o q i c))
  (fun p=>w e s 0 5 8 3 6 rfl d o p h c))))
  (fun m=>b e 1 6 (fun n=>b e 3 7 (fun o=>b e 3 5 (fun p=>w e s 0 2 5 3 7 rfl z j p o g)
  (fun p=>b e 4 6 (fun q=>b e 1 5 (fun r=>w e s 1 5 2 4 6 rfl r j l q n)
  (fun r=>w e s 0 3 5 1 4 rfl a p r m f))
  (fun q=>w e s 0 4 6 3 5 rfl f q h p d)))
  (fun o=>b e 2 7 (fun p=>b e 1 7 (fun q=>b e 4 6 (fun r=>w e s 1 6 4 2 7 rfl n r l p q)
  (fun r=>b e 1 5 (fun t=>w e s 0 2 5 1 7 rfl z j t q g)
  (fun t=>w e s 0 5 1 4 6 rfl d t m r c)))
  (fun q=>w e s 0 3 7 1 4 rfl a o q m f))
  (fun p=>w e s 0 3 7 2 6 rfl a o p i c)))
  (fun n=>w e s 0 3 6 1 4 rfl a h n m f)))
  (fun l=>w e s 0 3 6 2 4 rfl a h i l f))
  (fun j=>w e s 0 3 6 2 5 rfl a h i j d))))
  (fun g=>b e 4 7 (fun h=>b e 3 8 (fun i=>b e 1 7 (fun j=>b e 5 8 (fun l=>b e 1 5 (fun m=>b e 4 8 (fun n=>w e s 1 5 8 4 7 rfl m l n h j)
  (fun n=>b e 3 7 (fun o=>w e s 1 5 8 3 7 rfl m l i o j)
  (fun o=>b e 2 7 (fun p=>b e 2 8 (fun q=>w e s 1 5 8 2 7 rfl m l q p j)
  (fun q=>b e 2 6 (fun r=>b e 2 5 (fun t=>b e 3 6 (fun u=>w e s 2 5 8 3 6 rfl t l i u r)
  (fun u=>b e 5 7 (fun v=>b e 6 8 (fun x=>w e s 2 6 8 5 7 rfl r x l v p)
  (fun x=>w e s 0 3 6 8 4 rfl a u x n f))
  (fun v=>w e s 0 5 7 3 6 rfl d v o u c)))
  (fun t=>w e s 0 4 8 2 5 rfl f n q t d))
  (fun r=>w e s 0 4 8 2 6 rfl f n q r c)))
  (fun p=>b e 2 8 (fun q=>b e 2 6 (fun r=>b e 1 6 (fun t=>w e s 1 5 8 2 6 rfl m l q r t)
  (fun t=>b e 1 3 (fun u=>b e 2 5 (fun v=>w e s 1 3 8 2 5 rfl u i q v m)
  (fun v=>w e s 0 3 7 2 5 rfl a o p v d))
  (fun u=>w e s 0 6 1 3 7 rfl c t u o g)))
  (fun r=>w e s 0 3 7 2 6 rfl a o p r c))
  (fun q=>w e s 0 4 8 2 7 rfl f n q p g)))))
  (fun m=>b e 1 3 (fun n=>b e 5 7 (fun o=>w e s 1 3 8 5 7 rfl n i l o j)
  (fun o=>b e 4 8 (fun p=>w e s 1 3 8 4 7 rfl n i p h j)
  (fun p=>b e 1 6 (fun q=>b e 1 8 (fun r=>b e 1 4 (fun t=>b e 3 7 (fun u=>w e s 1 4 7 3 8 rfl t h u i r)
  (fun u=>b e 3 6 (fun v=>b e 3 5 (fun x=>w e s 1 6 3 5 8 rfl q v x l r)
  (fun x=>b e 2 6 (fun y=>b e 2 5 (fun A=>w e s 1 6 2 5 8 rfl q y A l r)
  (fun A=>b e 2 4 (fun B=>w e s 1 3 6 2 4 rfl n v y B t)
  (fun B=>w e s 0 3 5 2 4 rfl a x A B f)))
  (fun y=>b e 2 5 (fun A=>b e 2 7 (fun B=>w e s 1 7 2 5 8 rfl j B A l r)
  (fun B=>w e s 0 3 7 2 6 rfl a u B y c))
  (fun A=>w e s 0 3 5 2 6 rfl a x A y c))))
  (fun v=>w e s 0 5 7 3 6 rfl d o u v c)))
  (fun t=>w e s 0 4 1 5 7 rfl f t m o g))
  (fun r=>w e s 0 4 8 1 5 rfl f p r m d))
  (fun q=>w e s 0 6 1 5 7 rfl c q m o g))))
  (fun n=>b e 3 7 (fun o=>b e 3 6 (fun p=>b e 5 7 (fun q=>b e 6 8 (fun r=>w e s 3 6 8 5 7 rfl p r l q o)
  (fun r=>b e 1 8 (fun t=>b e 3 5 (fun u=>w e s 1 7 3 5 8 rfl j o u l t)
  (fun u=>b e 1 4 (fun v=>w e s 1 4 7 3 8 rfl v h o i t)
  (fun v=>w e s 0 3 5 1 4 rfl a u m v f)))
  (fun t=>w e s 0 3 1 8 6 rfl a n t r c)))
  (fun q=>w e s 0 3 1 5 7 rfl a n m q g))
  (fun p=>w e s 0 5 1 3 6 rfl d m n p c))
  (fun o=>w e s 0 5 1 3 7 rfl d m n o g))))
  (fun l=>b e 6 8 (fun m=>b e 4 8 (fun n=>b e 1 6 (fun o=>w e s 1 6 8 4 7 rfl o m n h j)
  (fun o=>b e 1 3 (fun p=>w e s 1 3 8 4 7 rfl p i n h j)
  (fun p=>b e 3 7 (fun q=>b e 4 6 (fun r=>w e s 3 7 4 6 8 rfl q h r m i)
  (fun r=>w e s 0 3 1 6 4 rfl a p o r f))
  (fun q=>w e s 0 6 1 3 7 rfl c o p q g))))
  (fun n=>b e 4 6 (fun o=>b e 1 8 (fun p=>w e s 1 7 4 6 8 rfl j h o m p)
  (fun p=>b e 1 6 (fun q=>b e 5 7 (fun r=>b e 1 5 (fun t=>w e s 1 5 7 4 6 rfl t r h o q)
  (fun t=>w e s 0 4 8 1 5 rfl f n p t d))
  (fun r=>w e s 0 4 8 5 7 rfl f n l r g))
  (fun q=>w e s 0 4 8 1 6 rfl f n p q c)))
  (fun o=>w e s 0 5 8 4 6 rfl d l n o c)))
  (fun m=>b e 5 7 (fun n=>b e 4 6 (fun o=>b e 3 6 (fun p=>b e 3 5 (fun q=>w e s 3 5 7 4 6 rfl q n h o p)
  (fun q=>w e s 0 3 5 8 6 rfl a q l m c))
  (fun p=>w e s 0 3 6 8 5 rfl a p m l d))
  (fun o=>w e s 0 4 6 8 5 rfl f o m l d))
  (fun n=>w e s 0 6 8 5 7 rfl c m l n g))))
  (fun j=>b e 1 4 (fun l=>b e 1 6 (fun m=>b e 3 6 (fun n=>b e 4 8 (fun o=>w e s 1 4 8 3 6 rfl l o i n m)
  (fun o=>b e 1 8 (fun p=>b e 4 6 (fun q=>w e s 1 4 6 3 8 rfl l q n i p)
  (fun q=>b e 5 8 (fun r=>b e 3 5 (fun t=>w e s 1 6 3 5 8 rfl m n t r p)
  (fun t=>b e 1 5 (fun u=>w e s 1 5 8 3 6 rfl u r i n m)
  (fun u=>w e s 0 3 5 1 7 rfl a t u j g)))
  (fun r=>w e s 0 5 8 4 6 rfl d r o q c)))
  (fun p=>w e s 0 4 8 1 7 rfl f o p j g)))
  (fun n=>b e 1 3 (fun o=>b e 2 6 (fun p=>b e 2 7 (fun q=>w e s 1 4 7 2 6 rfl l h q p m)
  (fun q=>b e 2 8 (fun r=>w e s 1 3 8 2 6 rfl o i r p m)
  (fun r=>b e 6 8 (fun t=>b e 4 6 (fun u=>w e s 1 3 8 6 4 rfl o i t u l)
  (fun u=>b e 2 4 (fun v=>b e 1 8 (fun x=>w e s 1 4 2 6 8 rfl l v p t x)
  (fun x=>b e 5 8 (fun y=>b e 3 5 (fun A=>w e s 1 3 5 8 6 rfl o A y t m)
  (fun A=>w e s 0 4 6 3 5 rfl f u n A d))
  (fun y=>w e s 0 5 8 1 7 rfl d y x j g)))
  (fun v=>w e s 0 6 4 2 7 rfl c u v q g)))
  (fun t=>w e s 0 6 8 2 7 rfl c t r q g))))
  (fun p=>b e 2 7 (fun q=>b e 2 5 (fun r=>b e 1 5 (fun t=>w e s 1 4 7 2 5 rfl l h q r t)
  (fun t=>b e 3 7 (fun u=>b e 5 8 (fun v=>w e s 2 5 8 3 7 rfl r v i u q)
  (fun v=>b e 1 8 (fun x=>w e s 1 4 7 3 8 rfl l h u i x)
  (fun x=>w e s 0 5 8 1 7 rfl d v x j g)))
  (fun u=>w e s 0 3 7 1 5 rfl a u j t d)))
  (fun r=>w e s 0 3 6 2 5 rfl a n p r d))
  (fun q=>w e s 0 3 6 2 7 rfl a n p q g)))
  (fun o=>w e s 0 6 3 1 7 rfl c n o j g)))
  (fun m=>b e 4 6 (fun n=>b e 3 7 (fun o=>b e 6 8 (fun p=>w e s 3 7 4 6 8 rfl o h n p i)
  (fun p=>b e 1 8 (fun q=>w e s 1 4 7 3 8 rfl l h o i q)
  (fun q=>w e s 0 6 8 1 7 rfl c p q j g)))
  (fun o=>w e s 0 3 7 1 6 rfl a o j m c))
  (fun n=>w e s 0 4 6 1 7 rfl f n m j g)))
  (fun l=>b e 4 6 (fun m=>b e 5 7 (fun n=>b e 3 7 (fun o=>b e 6 8 (fun p=>w e s 3 7 4 6 8 rfl o h m p i)
  (fun p=>b e 1 8 (fun q=>b e 1 5 (fun r=>w e s 1 5 7 3 8 rfl r n o i q)
  (fun r=>b e 3 5 (fun t=>b e 4 8 (fun u=>w e s 3 5 7 4 8 rfl t n h u i)
  (fun u=>b e 3 6 (fun v=>w e s 3 5 7 4 6 rfl t n h m v)
  (fun v=>w e s 0 3 6 8 4 rfl a v p u f)))
  (fun t=>w e s 0 3 5 1 4 rfl a t r l f)))
  (fun q=>w e s 0 4 1 8 6 rfl f l q p c)))
  (fun o=>w e s 0 3 7 1 4 rfl a o j l f))
  (fun n=>w e s 0 4 1 7 5 rfl f l j n d))
  (fun m=>w e s 0 6 4 1 7 rfl c m l j g))))
  (fun i=>b e 5 8 (fun j=>b e 4 8 (fun l=>b e 1 5 (fun m=>b e 1 7 (fun n=>w e s 1 5 8 4 7 rfl m j l h n)
  (fun n=>b e 1 8 (fun o=>b e 5 7 (fun p=>w e s 1 5 7 4 8 rfl m p h l o)
  (fun p=>b e 1 6 (fun q=>b e 4 6 (fun r=>w e s 1 5 8 4 6 rfl m j l r q)
  (fun r=>b e 1 4 (fun t=>b e 6 8 (fun u=>b e 1 3 (fun v=>b e 3 7 (fun x=>w e s 1 3 7 4 8 rfl v x h l o)
  (fun x=>b e 3 6 (fun y=>w e s 1 3 6 8 4 rfl v y u l t)
  (fun y=>w e s 0 4 6 3 7 rfl f r y x g)))
  (fun v=>w e s 0 3 1 7 5 rfl a v n p d))
  (fun u=>w e s 0 3 8 6 4 rfl a i u r f))
  (fun t=>w e s 0 4 1 7 5 rfl f t n p d)))
  (fun q=>w e s 0 5 7 1 6 rfl d p n q c)))
  (fun o=>w e s 0 3 8 1 7 rfl a i o n g)))
  (fun m=>b e 1 8 (fun n=>b e 1 3 (fun o=>b e 3 7 (fun p=>w e s 1 3 7 4 8 rfl o p h l n)
  (fun p=>b e 6 8 (fun q=>b e 1 7 (fun r=>b e 4 6 (fun t=>w e s 1 7 4 6 8 rfl r h t q n)
  (fun t=>b e 1 6 (fun u=>w e s 1 6 8 4 7 rfl u q l h r)
  (fun u=>w e s 0 4 6 1 5 rfl f t u m d)))
  (fun r=>w e s 0 3 7 1 5 rfl a p r m d))
  (fun q=>w e s 0 6 8 3 7 rfl c q i p g)))
  (fun o=>b e 3 7 (fun p=>b e 3 5 (fun q=>w e s 3 5 8 4 7 rfl q j l h p)
  (fun q=>b e 6 8 (fun r=>b e 3 6 (fun t=>w e s 3 6 8 4 7 rfl t r l h p)
  (fun t=>w e s 0 5 1 3 6 rfl d m o t c))
  (fun r=>w e s 0 5 3 8 6 rfl d q i r c)))
  (fun p=>w e s 0 5 1 3 7 rfl d m o p g)))
  (fun n=>w e s 0 3 8 1 5 rfl a i n m d)))
  (fun l=>b e 3 7 (fun m=>b e 3 6 (fun n=>b e 3 5 (fun o=>b e 4 6 (fun p=>b e 5 7 (fun q=>w e s 3 5 7 4 6 rfl o q h p n)
  (fun q=>b e 1 8 (fun r=>b e 1 7 (fun t=>w e s 1 7 3 5 8 rfl t m o j r)
  (fun t=>b e 1 6 (fun u=>w e s 1 6 3 5 8 rfl u n o j r)
  (fun u=>w e s 0 5 7 1 6 rfl d q t u c)))
  (fun r=>b e 1 7 (fun t=>b e 1 4 (fun u=>w e s 1 4 6 3 7 rfl u p n m t)
  (fun u=>w e s 0 3 8 1 4 rfl a i r u f))
  (fun t=>w e s 0 3 8 1 7 rfl a i r t g))))
  (fun p=>w e s 0 3 8 4 6 rfl a i l p c))
  (fun o=>w e s 0 4 8 3 5 rfl f l i o d))
  (fun n=>w e s 0 4 8 3 6 rfl f l i n c))
  (fun m=>w e s 0 4 8 3 7 rfl f l i m g)))
  (fun j=>b e 3 7 (fun l=>b e 3 6 (fun m=>b e 5 7 (fun n=>b e 4 6 (fun o=>b e 3 5 (fun p=>w e s 3 5 7 4 6 rfl p n h o m)
  (fun p=>b e 6 8 (fun q=>b e 4 8 (fun r=>w e s 3 6 8 4 7 rfl m q r h l)
  (fun r=>w e s 0 3 5 8 4 rfl a p j r f))
  (fun q=>w e s 0 3 5 8 6 rfl a p j q c)))
  (fun o=>b e 4 8 (fun p=>b e 6 8 (fun q=>w e s 3 6 8 4 7 rfl m q p h l)
  (fun q=>w e s 0 3 8 6 4 rfl a i q o f))
  (fun p=>w e s 0 3 8 4 6 rfl a i p o c)))
  (fun n=>w e s 0 3 8 5 7 rfl a i j n g))
  (fun m=>w e s 0 5 8 3 6 rfl d j i m c))
  (fun l=>w e s 0 5 8 3 7 rfl d j i l g))))
  (fun h=>b e 1 7 (fun i=>b e 4 8 (fun j=>b e 1 4 (fun l=>b e 2 7 (fun m=>b e 2 8 (fun n=>w e s 1 4 8 2 7 rfl l j n m i)
  (fun n=>b e 2 4 (fun o=>b e 1 8 (fun p=>w e s 1 7 2 4 8 rfl i m o j p)
  (fun p=>b e 3 8 (fun q=>b e 3 7 (fun r=>w e s 1 4 8 3 7 rfl l j q r i)
  (fun r=>b e 3 6 (fun t=>b e 1 6 (fun u=>w e s 1 4 8 3 6 rfl l j q t u)
  (fun u=>b e 1 3 (fun v=>b e 5 8 (fun x=>b e 5 7 (fun y=>w e s 1 3 8 5 7 rfl v q x y i)
  (fun y=>b e 3 5 (fun A=>w e s 1 3 5 8 4 rfl v A x j l)
  (fun A=>w e s 0 3 5 7 4 rfl a A y h f)))
  (fun x=>w e s 0 5 8 1 6 rfl d x p u c))
  (fun v=>w e s 0 6 1 3 7 rfl c u v r g)))
  (fun t=>w e s 0 4 7 3 6 rfl f h r t c)))
  (fun q=>b e 2 6 (fun r=>b e 4 6 (fun t=>w e s 1 4 6 2 7 rfl l t r m i)
  (fun t=>b e 5 7 (fun u=>b e 1 5 (fun v=>w e s 1 4 2 7 5 rfl l o m u v)
  (fun v=>w e s 0 3 8 1 5 rfl a q p v d))
  (fun u=>w e s 0 5 7 4 6 rfl d u h t c)))
  (fun r=>w e s 0 3 8 2 6 rfl a q n r c))))
  (fun o=>b e 2 6 (fun p=>b e 4 6 (fun q=>w e s 1 4 6 2 7 rfl l q p m i)
  (fun q=>b e 5 7 (fun r=>b e 5 8 (fun t=>w e s 1 4 8 5 7 rfl l j t r i)
  (fun t=>w e s 0 4 2 8 5 rfl f o n t d))
  (fun r=>w e s 0 5 7 4 6 rfl d r h q c)))
  (fun p=>w e s 0 6 2 4 7 rfl c p o h g))))
  (fun m=>b e 2 6 (fun n=>b e 2 5 (fun o=>b e 4 6 (fun p=>b e 5 8 (fun q=>w e s 2 5 8 4 6 rfl o q j p n)
  (fun q=>b e 2 8 (fun r=>b e 1 6 (fun t=>w e s 1 4 8 2 6 rfl l j r n t)
  (fun t=>b e 1 8 (fun u=>w e s 1 4 6 2 8 rfl l p n r u)
  (fun u=>w e s 0 5 8 1 6 rfl d q u t c)))
  (fun r=>w e s 0 5 8 2 7 rfl d q r m g)))
  (fun p=>b e 2 4 (fun q=>b e 5 7 (fun r=>w e s 1 4 2 5 7 rfl l q o r i)
  (fun r=>w e s 0 5 7 4 6 rfl d r h p c))
  (fun q=>w e s 0 6 4 2 7 rfl c p q m g)))
  (fun o=>w e s 0 4 7 2 5 rfl f h m o d))
  (fun n=>w e s 0 4 7 2 6 rfl f h m n c)))
  (fun l=>b e 1 6 (fun m=>b e 1 5 (fun n=>b e 1 3 (fun o=>b e 2 7 (fun p=>b e 5 8 (fun q=>b e 4 6 (fun r=>w e s 1 5 8 4 6 rfl n q j r m)
  (fun r=>b e 2 8 (fun t=>w e s 1 5 8 2 7 rfl n q t p i)
  (fun t=>b e 5 7 (fun u=>b e 2 4 (fun v=>w e s 2 4 8 5 7 rfl v j q u p)
  (fun v=>b e 6 8 (fun x=>w e s 1 6 8 5 7 rfl m x q u i)
  (fun x=>w e s 0 4 2 8 6 rfl f v t x c)))
  (fun u=>w e s 0 5 7 4 6 rfl d u h r c))))
  (fun q=>b e 1 8 (fun r=>b e 2 4 (fun t=>w e s 1 7 2 4 8 rfl i p t j r)
  (fun t=>b e 2 6 (fun u=>b e 6 8 (fun v=>w e s 1 7 2 6 8 rfl i p u v r)
  (fun v=>b e 5 7 (fun x=>w e s 1 5 7 2 6 rfl n x p u m)
  (fun x=>w e s 0 6 8 5 7 rfl c v q x g)))
  (fun u=>w e s 0 6 2 4 7 rfl c u t h g)))
  (fun r=>w e s 0 4 1 8 5 rfl f l r q d)))
  (fun p=>b e 2 6 (fun q=>b e 2 5 (fun r=>b e 5 7 (fun t=>w e s 1 6 2 5 7 rfl m q r t i)
  (fun t=>b e 3 5 (fun u=>w e s 1 3 5 2 6 rfl o u r q m)
  (fun u=>w e s 0 3 5 7 4 rfl a u t h f)))
  (fun r=>w e s 0 4 7 2 5 rfl f h p r d))
  (fun q=>w e s 0 4 7 2 6 rfl f h p q c)))
  (fun o=>w e s 0 3 1 4 7 rfl a o l h g))
  (fun n=>w e s 0 5 1 4 7 rfl d n l h g))
  (fun m=>w e s 0 6 1 4 7 rfl c m l h g)))
  (fun j=>b e 6 8 (fun l=>b e 5 8 (fun m=>b e 3 8 (fun n=>b e 2 5 (fun o=>b e 3 7 (fun p=>b e 1 6 (fun q=>w e s 1 6 8 3 7 rfl q l n p i)
  (fun q=>b e 1 5 (fun r=>w e s 1 5 8 3 7 rfl r m n p i)
  (fun r=>b e 5 7 (fun t=>b e 3 6 (fun u=>w e s 3 6 8 5 7 rfl u l m t p)
  (fun u=>w e s 0 3 6 1 5 rfl a u q r d))
  (fun t=>w e s 0 6 1 5 7 rfl c q r t g))))
  (fun p=>b e 3 6 (fun q=>b e 2 6 (fun r=>w e s 2 5 8 3 6 rfl o m n q r)
  (fun r=>b e 2 4 (fun t=>b e 4 6 (fun u=>w e s 2 4 6 8 5 rfl t u l m o)
  (fun u=>w e s 0 3 7 4 6 rfl a p h u c))
  (fun t=>w e s 0 6 2 4 7 rfl c r t h g)))
  (fun q=>w e s 0 4 7 3 6 rfl f h p q c)))
  (fun o=>b e 2 8 (fun p=>b e 2 7 (fun q=>b e 1 6 (fun r=>w e s 1 6 8 2 7 rfl r l p q i)
  (fun r=>b e 1 5 (fun t=>w e s 1 5 8 2 7 rfl t m p q i)
  (fun t=>b e 1 3 (fun u=>w e s 1 3 8 2 7 rfl u n p q i)
  (fun u=>b e 5 7 (fun v=>b e 3 5 (fun x=>w e s 2 7 5 3 8 rfl q v x n p)
  (fun x=>w e s 0 3 5 1 6 rfl a x t r c))
  (fun v=>w e s 0 3 1 5 7 rfl a u t v g)))))
  (fun q=>w e s 0 4 7 2 5 rfl f h q o d))
  (fun p=>w e s 0 4 8 2 5 rfl f j p o d)))
  (fun n=>w e s 0 3 8 4 7 rfl a n j h g))
  (fun m=>w e s 0 5 8 4 7 rfl d m j h g))
  (fun l=>w e s 0 6 8 4 7 rfl c l j h g)))
  (fun i=>b e 1 6 (fun j=>b e 1 5 (fun l=>b e 1 3 (fun m=>b e 5 8 (fun n=>b e 2 5 (fun o=>b e 2 6 (fun p=>b e 1 8 (fun q=>w e s 1 6 2 5 8 rfl j p o n q)
  (fun q=>b e 2 8 (fun r=>w e s 1 5 8 2 6 rfl l n r p j)
  (fun r=>b e 2 4 (fun t=>b e 4 6 (fun u=>w e s 1 5 2 4 6 rfl l o t u j)
  (fun u=>b e 3 6 (fun v=>w e s 1 3 6 2 5 rfl m v p o l)
  (fun v=>w e s 0 3 6 4 7 rfl a v u h g)))
  (fun t=>w e s 1 7 4 2 8 rfl i h t r q))))
  (fun p=>b e 2 4 (fun q=>b e 4 6 (fun r=>w e s 1 5 2 4 6 rfl l o q r j)
  (fun r=>b e 1 4 (fun t=>b e 1 8 (fun u=>w e s 1 4 2 5 8 rfl t q o n u)
  (fun u=>b e 6 8 (fun v=>b e 3 6 (fun x=>w e s 1 3 6 8 5 rfl m x v n l)
  (fun x=>w e s 0 3 6 4 7 rfl a x r h g))
  (fun v=>w e s 0 6 8 1 7 rfl c v u i g)))
  (fun t=>w e s 0 6 4 1 7 rfl c r t i g)))
  (fun q=>w e s 0 6 2 4 7 rfl c p q h g)))
  (fun o=>b e 2 7 (fun p=>b e 3 6 (fun q=>b e 3 8 (fun r=>w e s 1 5 8 3 6 rfl l n r q j)
  (fun r=>b e 6 8 (fun t=>w e s 1 3 6 8 5 rfl m q t n l)
  (fun t=>b e 4 8 (fun u=>b e 4 6 (fun v=>w e s 1 5 8 4 6 rfl l n u v j)
  (fun v=>w e s 0 3 8 6 4 rfl a r t v f))
  (fun u=>w e s 0 3 8 4 7 rfl a r u h g))))
  (fun q=>b e 3 7 (fun r=>b e 2 6 (fun t=>w e s 1 3 7 2 6 rfl m r p t j)
  (fun t=>w e s 0 3 6 2 5 rfl a q t o d))
  (fun r=>w e s 0 4 7 3 6 rfl f h r q c)))
  (fun p=>w e s 0 4 7 2 5 rfl f h p o d)))
  (fun n=>b e 4 8 (fun o=>b e 1 8 (fun p=>b e 2 6 (fun q=>b e 2 4 (fun r=>w e s 1 6 2 4 8 rfl j q r o p)
  (fun r=>b e 2 5 (fun t=>b e 6 8 (fun u=>w e s 1 5 2 6 8 rfl l t q u p)
  (fun u=>b e 3 6 (fun v=>w e s 1 3 6 2 5 rfl m v q t l)
  (fun v=>w e s 0 3 6 8 5 rfl a v u n d)))
  (fun t=>w e s 0 5 2 4 7 rfl d t r h g)))
  (fun q=>b e 2 4 (fun r=>b e 2 5 (fun t=>w e s 1 5 2 4 8 rfl l t r o p)
  (fun t=>b e 2 8 (fun u=>b e 4 6 (fun v=>w e s 1 6 4 2 8 rfl j v r u p)
  (fun v=>w e s 0 4 6 2 5 rfl f v q t d))
  (fun u=>w e s 0 5 8 2 6 rfl d n u q c)))
  (fun r=>w e s 0 6 2 4 7 rfl c q r h g)))
  (fun p=>w e s 0 5 8 1 7 rfl d n p i g))
  (fun o=>w e s 0 5 8 4 7 rfl d n o h g)))
  (fun m=>w e s 0 3 1 7 4 rfl a m i h f))
  (fun l=>w e s 0 4 7 1 5 rfl f h i l d))
  (fun j=>w e s 0 4 7 1 6 rfl f h i j c))))))))

end Erdos556.FiveDisjoint

theorem result : ChordCycle := Erdos556.FiveDisjoint.chord

end Chords

namespace Pentagon

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end

-- GraphPartition
section
namespace Erdos556

variable {m : Nat}

def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)

end Erdos556
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- Cut
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2
end Erdos556.Levels
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h
end Erdos556.Levels
end

-- Pentagon
section
namespace Erdos556.Pentagon
open Finset SimpleGraph Six Levels

abbrev V := Fin 17
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B C D S U : Finset V}
    {a b c d e x y z : V} {n m : ℕ}

def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def Off (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ G.Adj x y

def Strip (G : SimpleGraph V) (A : Finset V) (n : ℕ) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = n ∧ (∀ x ∈ l, x ∈ A) ∧
    ∀ i j : ℕ, ∀ hi : i < l.length, ∀ hj : j < l.length, i+1 < j → ¬G.Adj l[i] l[j]

structure Bad (G : SimpleGraph V) : Prop where
  stop : ∀ {a b c d e : V}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e a → [a,b,c,d,e].Nodup → False
  cap : ∀ {A n}, Strip G A n → n ≤ 8
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Strip.join (f : Strip G A n) (g : Strip G B m) (sep : Off G A B) :
    Strip G (A ∪ B) (n+m) := by
  obtain ⟨l,ln,ll,lm,le⟩ := f
  obtain ⟨r,rn,rl,rm,re⟩ := g
  refine ⟨l++r,List.nodup_append.mpr ⟨ln,rn,fun x hx y hy => (sep x (lm x hx) y (rm y hy)).1⟩,
    by simp [ll,rl],?_,?_⟩
  · intro x hx
    exact mem_union.mpr ((List.mem_append.mp hx).imp (lm _) (rm _))
  intro i j hi hj ij
  simp only [List.length_append] at hi hj
  by_cases h : j < l.length
  · rw [List.getElem_append_left h,List.getElem_append_left (by omega : i < l.length)]
    exact le _ _ _ _ ij
  rw [List.getElem_append_right (by omega : l.length ≤ j)]
  by_cases t : i < l.length
  · rw [List.getElem_append_left t]
    exact (sep _ (lm _ (List.getElem_mem ..)) _ (rm _ (List.getElem_mem ..))).2
  rw [List.getElem_append_right (by omega : l.length ≤ i)]
  exact re _ _ _ _ (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Off.flip (h : Off G A B) : Off G B A :=
  fun x hx y hy => ⟨(h _ hy _ hx).1.symm,fun a => (h _ hy _ hx).2 a.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Off.union (h : Off G A B) (k : Off G A C) : Off G A (B ∪ C) :=
  fun x hx y hy => (mem_union.mp hy).elim (h x hx y) (k x hx y)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Free.strip (h : Free G A) : Strip G A #A :=
  ⟨A.toList,A.nodup_toList,A.length_toList,fun _ hx => mem_toList.mp hx,
   fun _ _ _ _ _ => h _ (mem_toList.mp (List.getElem_mem ..)) _ (mem_toList.mp (List.getElem_mem ..))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem two (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) : Strip G A 2 := by
  refine ⟨[a,b],by simp [ab],rfl,by simp [ha,hb],?_⟩
  intro i j hi hj h
  simp at hj
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (h : 2 ≤ #A) : Strip G A 2 := by
  obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
  exact two hx hy n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem three (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b)
    (bc : b ≠ c) (ac : a ≠ c) (no : ¬G.Adj a c) : Strip G A 3 := by
  refine ⟨[a,b,c],by simp [ab,ac,bc],rfl,by simp [ha,hb,hc],?_⟩
  intro i j hi hj h
  simp only [List.length_cons,List.length_nil] at hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 2 := by omega
  exact no
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.freeCap (h : Bad G) (i : Free G A) : #A ≤ 8 := h.cap i.strip
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.clique (h : Bad G) (no : ¬Strip G A 3) (sz : 3 ≤ #A) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b := by
  intro x hx y hy ne
  have q := card_erase_of_mem hx
  have w := card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩ : y ∈ A.erase x)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((A.erase x).erase y) by omega)
  simp only [mem_erase] at hz
  exact Classical.byContradiction fun n => no (three hx hz.2.2 hy hz.2.1.symm hz.1 ne n)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.smallClique (h : Bad G) (cl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) :
    #A ≤ 4 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < #A by omega)
  have sz : #({a,b,c} : Finset V) = 3 := by simp [ab,ac,bc]
  have sub : ({a,b,c} : Finset V) ⊆ A := by simp [insert_subset_iff,ha,hb,hc]
  obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp (show 1 < #(A \ {a,b,c}) by
    rw [card_sdiff_of_subset sub,sz];omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd he
  apply h.stop (cl _ ha _ hb ab) (cl _ hb _ hc bc) (cl _ hc _ hd.1 (Ne.symm hd.2.2.2))
    (cl _ hd.1 _ he.1 de) (cl _ he.1 _ ha he.2.1)
  simp; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Strip.weaken (f : Strip G A n) (s : A ⊆ B) : Strip G B n := by
  obtain ⟨l,a,b,c,d⟩ := f
  exact ⟨l,a,b,fun x hx => s (c x hx),d⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem four (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (nd : [a,b,c,d].Nodup) (ac : ¬ G.Adj a c) (ad : ¬G.Adj a d) (bd : ¬G.Adj b d) :
    Strip G A 4 := by
  refine ⟨[a,b,c,d],nd,rfl,by simp [ha,hb,hc,hd],?_⟩
  intro i j hi hj h
  simp only [List.length_cons,List.length_nil] at hj
  rcases show i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 3 by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ac
  · exact ad
  · exact bd

def Short (G : SimpleGraph V) (A : Finset V) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, G.Adj a b → G.Adj b c →
    G.Adj c d → [a,b,c,d].Nodup → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shortFour (sh : Short G A) (sz : 5 ≤ #A) : Strip G A 4 := by
  by_cases path : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ c ∧ G.Adj a b ∧ G.Adj b c
  · obtain ⟨a,ha,b,hb,c,hc,ac,ab,bc⟩ := path
    have sub : ({a,b,c} : Finset V) ⊆ A := by simp [insert_subset_iff,ha,hb,hc]
    obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp (show 1 < #(A \ {a,b,c}) by
      rw [card_sdiff_of_subset sub];simp [ab.ne,bc.ne,ac];omega)
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd he
    have h1 := ab.ne
    have h2 := bc.ne
    refine four ha hc hd.1 he.1 (by simp;grind) ?_ ?_ ?_
    · intro edge; apply sh _ hc _ hb _ ha _ hd.1 bc.symm ab.symm edge; simp;grind
    · intro edge; apply sh _ hc _ hb _ ha _ he.1 bc.symm ab.symm edge; simp;grind
    · intro edge; apply sh _ ha _ hb _ hc _ he.1 ab bc edge; simp;grind
  by_cases ed : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := ed
    obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < #(A \ {a,b}) by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb] : ({a,b} : Finset V) ⊆ A)]
      simp [ab.ne];omega)
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hc hd
    have h1 := ab.ne
    refine four ha hb hc.1 hd.1 (by simp;grind) ?_ ?_ ?_
    · exact fun e => path ⟨b,hb,a,ha,c,hc.1,(Ne.symm hc.2.2),ab.symm,e⟩
    · exact fun e => path ⟨b,hb,a,ha,d,hd.1,(Ne.symm hd.2.2),ab.symm,e⟩
    · exact fun e => path ⟨a,ha,b,hb,d,hd.1,(Ne.symm hd.2.1),ab,e⟩
  have f : Free G A := fun a ha b hb h => ed ⟨a,ha,b,hb,h⟩
  obtain ⟨B,s,k⟩ := exists_subset_card_eq (show 4 ≤ #A by omega)
  have fb : Free G B := fun _ x _ y => f _ (s x) _ (s y)
  exact k ▸ fb.strip.weaken s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem shortThree (sh : Short G A) (sz : 4 ≤ #A) : Strip G A 3 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < #A by omega)
  by_cases w : G.Adj a b
  · by_cases g : G.Adj b c
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < #(A \ {a,b,c}) by
        rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb,hc] : ({a,b,c} : Finset V) ⊆ A)]
        simp [ab,ac,bc];omega)
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hd
      exact three ha hb hd.1 ab (Ne.symm hd.2.2.1) (Ne.symm hd.2.1)
        (fun e => sh _ hc _ hb _ ha _ hd.1 g.symm w.symm e (by simp;grind))
    exact three hb ha hc ab.symm ac bc g
  exact three ha hc hb ac bc.symm ab w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext6 (h : Bad G) (f : Free G A) (sz : #A = 6) (hx : x ∉ A)
    (hy : y ∉ A) (hz : z ∉ A) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (q : Six.d G A x ≤ 1)
    (ny : ∀ i ∈ A, ¬G.Adj y i) (nz : ∀ i ∈ A, ¬G.Adj z i) : G.Adj x y := by
  by_contra no
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (filter_subset (G.Adj x) A) (show #(A.filter (G.Adj x)) ≤ 1 from q) (by omega : 1 ≤ #A)
  obtain ⟨a,rfl⟩ := card_eq_one.mp u
  have ha : a ∈ A := sub (mem_singleton_self _)
  have ax : a ≠ x := by grind
  have az : a ≠ z := by grind
  have ay : a ≠ y := by grind
  let R := A \ {a}
  have fr : Free G R := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have l : Strip G {a,x,z,y} 4 := four (by simp : a ∈ ({a,x,z,y} : Finset V))
    (by simp : x ∈ _) (by simp : z ∈ _) (by simp : y ∈ _) (by simp;grind)
    (fun e => nz _ ha e.symm) (fun e => ny _ ha e.symm) no
  have off : Off G {a,x,z,y} R := by
    intro t ht j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    have nx : ¬G.Adj x j := fun e => ne (s (mem_filter.mpr ⟨mj,e⟩))
    have na := f a ha j mj
    have yj := ny j mj
    have zj := nz j mj
    simp only [mem_insert,mem_singleton] at ht ne
    grind
  have size : #R = 5 := by rw [card_sdiff_of_subset sub,card_singleton,sz]
  have := h.cap (l.join fr.strip off)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext8 (h : Bad G) (f : Free G A) (sz : #A = 8) (hx : x ∉ A) :
    3 ≤ Six.d G A x := by
  by_contra! q
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (filter_subset (G.Adj x) A) (show #(A.filter (G.Adj x)) ≤ 2 from Nat.le_of_lt_succ q)
    (by omega : 2 ≤ #A)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #U by omega)
  have l : Strip G (insert x U) 3 :=
    three (mem_insert_of_mem ha) (mem_insert_self ..) (mem_insert_of_mem hb)
      (fun e => hx (e ▸ sub ha)) (fun e => hx (e.symm ▸ sub hb)) ab (f a (sub ha) b (sub hb))
  have fr : Free G (A \ U) := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have off : Off G (insert x U) (A \ U) := by
    intro t ht j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp ht with rfl|m
    · exact ⟨fun e => hx (e.symm ▸ mj),fun e => ne (s (mem_filter.mpr ⟨mj,e⟩))⟩
    exact ⟨fun e => ne (e ▸ m),f _ (sub m) _ mj⟩
  have k := h.cap (l.join fr.strip off)
  rw [card_sdiff_of_subset sub,u,sz] at k
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.ext7 (h : Bad G) (f : Free G A) (sz : #A = 7) (hx : x ∉ A)
    (hy : y ∉ A) (xy : x ≠ y) (qx : Six.d G A x ≤ 1) (qy : Six.d G A y ≤ 1)
    (sep : ∀ i ∈ A, G.Adj x i → ¬G.Adj y i) : False := by
  obtain ⟨U,s,sub,u⟩ := exists_subsuperset_card_eq
    (show N G A x ⊆ A \ N G A y from fun i m =>
      mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun e =>
        sep _ (mem_filter.mp m).1 (mem_filter.mp m).2 (mem_filter.mp e).2⟩)
    (show #(N G A x) ≤ 1 from qx) (show 1 ≤ #(A \ N G A y) by
      rw [card_sdiff_of_subset (show N G A y ⊆ A from filter_subset ..)]
      change #(N G A y) ≤ 1 at qy;omega)
  obtain ⟨a,rfl⟩ := card_eq_one.mp u
  obtain ⟨ha,na⟩ := mem_sdiff.mp (sub (mem_singleton_self _))
  obtain ⟨W,t,sb,w⟩ := exists_subsuperset_card_eq
    (show N G A y ⊆ A.erase a from fun i m =>
      mem_erase.mpr ⟨fun e => na (e ▸ m),(mem_filter.mp m).1⟩)
    (show #(N G A y) ≤ 1 from qy) (show 1 ≤ #(A.erase a) by rw [card_erase_of_mem ha,sz];decide)
  obtain ⟨b,rfl⟩ := card_eq_one.mp w
  obtain ⟨ba,hb⟩ := mem_erase.mp (sb (mem_singleton_self _))
  have nx (i) (hi : i ∈ A) (ia : i ≠ a) : ¬G.Adj x i :=
    fun e => ia (mem_singleton.mp (s (mem_filter.mpr ⟨hi,e⟩)))
  have ny (i) (hi : i ∈ A) (ib : i ≠ b) : ¬G.Adj y i :=
    fun e => ib (mem_singleton.mp (t (mem_filter.mpr ⟨hi,e⟩)))
  have l : Strip G {a,x,y,b} 4 :=
    four (by simp : a ∈ ({a,x,y,b} : Finset V)) (by simp : x ∈ _) (by simp : y ∈ _)
      (by simp : b ∈ _) (by simp;grind) (fun e => ny _ ha ba.symm e.symm) (f _ ha _ hb) (nx _ hb ba)
  let R := A \ {a,b}
  have fr : Free G R := fun _ m _ n => f _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1
  have off : Off G {a,x,y,b} R := by
    intro i hi j hj
    obtain ⟨mj,ne⟩ := mem_sdiff.mp hj
    simp only [mem_insert,mem_singleton,not_or] at hi ne
    have := nx _ mj ne.1
    have := ny _ mj ne.2
    have := f a ha j mj
    have := f b hb j mj
    grind
  have size : #R = 5 := by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff,ha,hb] : ({a,b} : Finset V) ⊆ A)]
    simp [ba.symm,sz]
  have := h.cap (l.join fr.strip off)
  omega

def low (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) :=
  (univ \ A).filter (fun x => Six.d G A x = j)

def high (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (j : ℕ) :=
  (univ \ A).filter (fun x => j ≤ Six.d G A x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem low_iff {j : ℕ} : x ∈ low G A j ↔ x ∉ A ∧ Six.d G A x = j := by
  simp [low]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem high_iff {j : ℕ} : x ∈ high G A j ↔ x ∉ A ∧ j ≤ Six.d G A x := by
  simp [high]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nilN (h : x ∈ low G A 0) : ∀ i ∈ A, ¬G.Adj x i := by
  have t : N G A x = ∅ := card_eq_zero.mp (low_iff.mp h).2
  intro i hi adj
  have m : i ∈ N G A x := mem_filter.mpr ⟨hi,adj⟩
  simp [t] at m
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem counts (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #A + #(high G A 2) + #(low G A 0) + #(low G A 1) = 17 := by
  let I := univ \ A
  have a := card_filter_add_card_filter_not (s:=I) (fun i => 2 ≤ Six.d G A i)
  let T := I.filter fun i => ¬ 2 ≤ Six.d G A i
  have b := card_filter_add_card_filter_not (s:=T) (fun i => Six.d G A i = 0)
  have e : T.filter (fun i => Six.d G A i = 0) = low G A 0 := by
    ext i; simp only [T,I,low,mem_filter];grind only
  have f : T.filter (fun i => ¬Six.d G A i = 0) = low G A 1 := by
    ext i; simp only [T,I,low,mem_filter];grind only
  rw [e,f] at b
  change #(high G A 2) + #T = #I at a
  have u : #I + #A = 17 := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ A)]
    have t := card_le_univ A
    simp only [card_univ,Fintype.card_fin] at *
    omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.cl0 (h : Bad G) (fr : Free G A) (sz : #A = 6) (hx : x ∈ low G A 0)
    (hy : y ∈ low G A 0) (ne : x ≠ y) (zbig : 3 ≤ #(low G A 0)) : G.Adj x y := by
  apply h.clique _ zbig _ hx _ hy ne
  intro strip
  have sep : Off G (low G A 0) A := fun _ m _ n =>
    ⟨fun e => (low_iff.mp m).1 (e.symm ▸ n),nilN m _ n⟩
  have := h.cap (strip.join fr.strip sep)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.cl1 (h : Bad G) (fr : Free G A) (sz : #A = 6) (hx : x ∈ low G A 1)
    (hy : y ∈ low G A 0) (zbig : 2 ≤ #(low G A 0)) : G.Adj x y := by
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < #((low G A 0).erase y) by
    rw [card_erase_of_mem hy]; omega)
  obtain ⟨zy,hz⟩ := mem_erase.mp mz
  obtain ⟨mx,dx⟩ := low_iff.mp hx
  obtain ⟨my,dy⟩ := low_iff.mp hy
  obtain ⟨mz,dz⟩ := low_iff.mp hz
  exact h.ext6 fr sz mx my mz (by grind) (by grind) zy.symm dx.le (nilN hy) (nilN hz)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.same (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i)
    (u : x ∉ A) (v : y ∉ A) (e : G.Adj x y) (xa : x ≠ a) (ya : y ≠ a)
    (mi : b ∈ A) (mj : c ∈ A) (xi : G.Adj x b) (yj : G.Adj y c) : b = c := by
  by_contra bc
  have ab := ha b mi
  have ac := ha c mj
  have := ab.ne
  have := ac.ne
  have := e.ne
  apply h.stop xi ab.symm ac yj.symm e.symm
  simp;grind

def Rich (G : SimpleGraph V) (A : Finset V) (a : V) :=
  ∀ i ∈ A, ∃ j ∈ A, ∃ x ∉ A, a ≠ x ∧ i ≠ j ∧ ¬G.Adj a x ∧ G.Adj i x ∧ G.Adj j x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.blocks (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i) (sz : #A = 6)
    (rich : Rich G A a) :
    Free G (high G A 2) ∧ Off G (low G A 1) (high G A 2) ∧ Short G (low G A 1) := by
  have da : Six.d G A a = 6 := by
    unfold Six.d N
    rwa [filter_true_of_mem ha]
  have noTri (x : V) (xo : x ∉ A) (dx : 1 ≤ Six.d G A x) (ax : G.Adj a x) : False := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(N G A x) from dx)
    obtain ⟨mi,xi⟩ := mem_filter.mp hi
    obtain ⟨j,mj,y,yo,ay,ij,non,iy,jy⟩ := rich i mi
    have aj := ha j mj
    have ai := ha i mi
    have xy : x ≠ y := fun eq => non (eq ▸ ax)
    apply h.stop ax xi iy jy.symm aj.symm
    have := ax.ne
    have := aj.ne
    have := ai.ne
    simp;grind
  have dis (x) (xo : x ∉ A) (dx : 1 ≤ Six.d G A x)
      (y) (yo : y ∉ A) (dy : 2 ≤ Six.d G A y) : ¬G.Adj x y := by
    intro xy
    have xa : x ≠ a := fun r => noTri y yo (by omega) (r ▸ xy)
    have ya : y ≠ a := fun r => noTri x xo dx (r ▸ xy.symm)
    obtain ⟨b,hb⟩ := card_pos.mp dx
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp dy
    obtain ⟨mc,ec⟩ := mem_filter.mp hc
    obtain ⟨md,ed⟩ := mem_filter.mp hd
    exact cd ((h.same ha xo yo xy xa ya mb mc eb ec).symm.trans (h.same ha xo yo xy xa ya mb md eb ed))
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨mx,dx⟩ := high_iff.mp hx
    obtain ⟨my,dy⟩ := high_iff.mp hy
    exact dis x mx (by omega) y my dy
  · intro x hx y hy
    obtain ⟨mx,dx⟩ := low_iff.mp hx
    obtain ⟨my,dy⟩ := high_iff.mp hy
    exact ⟨by grind,dis x mx dx.ge y my dy⟩
  intro x hx y hy z hz w hw xy yz zw nd
  obtain ⟨mx,dx⟩ := low_iff.mp hx
  obtain ⟨my,dy⟩ := low_iff.mp hy
  obtain ⟨mz,dz⟩ := low_iff.mp hz
  obtain ⟨mw,dw⟩ := low_iff.mp hw
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G A x) from show 0 < Six.d G A x by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(N G A y) from show 0 < Six.d G A y by omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < #(N G A z) from show 0 < Six.d G A z by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(N G A w) from show 0 < Six.d G A w by omega)
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  obtain ⟨mc,ec⟩ := mem_filter.mp hc
  obtain ⟨md,ed⟩ := mem_filter.mp hd
  obtain ⟨me,ee⟩ := mem_filter.mp he
  have bc := h.same ha mx my xy (by grind) (by grind) mb mc eb ec
  have cd := h.same ha my mz yz (by grind) (by grind) mc md ec ed
  have de := h.same ha mz mw zw (by grind) (by grind) md me ed ee
  subst c d e
  apply h.stop xy yz zw ee eb.symm
  simp at nd ⊢; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.largeLow (h : Bad G) (sz : #A = 6)
    (hy : Free G (high G A 2)) (sep : Off G (low G A 1) (high G A 2))
    (short : Short G (low G A 1)) (big : 5 ≤ #(high G A 2)) :
    2 ≤ #(low G A 0) := by
  have count := counts G A
  have cap := h.freeCap hy
  by_contra! low0
  by_cases yt : #(high G A 2) = 5
  · have := h.cap ((shortFour short (by omega)).join hy.strip sep)
    omega
  by_cases ys : #(high G A 2) = 6
  · have := h.cap ((shortThree short (by omega)).join hy.strip sep)
    omega
  have up := h.cap ((pair (by omega : 2 ≤ #(low G A 1))).join hy.strip sep)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.outside (h : Bad G) (fr : Free G A) (sz : #A = 6)
    (hy : Free G (high G A 2)) (sep : Off G (low G A 1) (high G A 2))
    (short : Short G (low G A 1)) (big : 5 ≤ #(high G A 2)) :
    let D := low G A 0 ∪ low G A 1
    (#D = 3 ∨ #D = 4) ∧ #D + #(high G A 2) = 11 ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y) := by
  let D := low G A 0 ∪ low G A 1
  have zd := h.largeLow sz hy sep short big
  have size := counts G A
  have card : #D = #(low G A 0) + #(low G A 1) := by
    apply card_union_of_disjoint
    exact disjoint_left.mpr fun x hx hy => by
      have := (low_iff.mp hx).2
      have := (low_iff.mp hy).2
      omega
  have cap := h.freeCap hy
  have l1 : #(low G A 1) ≤ 1 := by
    by_contra! hi
    have p := h.cap ((pair hi).join hy.strip sep)
    by_cases z3 : 3 ≤ #(low G A 0)
    · obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp z3
      obtain ⟨x,mx,y,my,xy⟩ := one_lt_card.mp hi
      have dif : ∀ i ∈ low G A 0, ∀ j ∈ low G A 1, i ≠ j := by
        intro i mi j mj eq
        subst j
        have := (low_iff.mp mi).2
        have := (low_iff.mp mj).2
        omega
      apply h.stop (h.cl0 fr sz ma mb ab z3) (h.cl1 fr sz mx mb zd).symm
        (h.cl1 fr sz mx mc zd) (h.cl1 fr sz my mc zd).symm (h.cl1 fr sz my ma zd)
      simp;grind
    have z2 : #(low G A 0) = 2 := by omega
    have free : Free G (low G A 1) := by
      intro x mx y my e
      obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp zd
      obtain ⟨nx,dx⟩ := low_iff.mp mx
      obtain ⟨ny,dy⟩ := low_iff.mp my
      obtain ⟨na,da⟩ := low_iff.mp ma
      obtain ⟨nb,db⟩ := low_iff.mp mb
      have xa := h.cl1 fr sz mx ma zd
      have xb := h.cl1 fr sz mx mb zd
      have ya := h.cl1 fr sz my ma zd
      have yb := h.cl1 fr sz my mb zd
      have := e.ne
      have ext : ∀ i ∈ low G A 1, i ≠ x → i ≠ y → False := by
        intro i mi ix iy
        obtain ⟨ni,di⟩ := low_iff.mp mi
        apply h.stop e ya (h.cl1 fr sz mi ma zd).symm (h.cl1 fr sz mi mb zd) xb.symm
        simp;grind
      have sub : low G A 1 ⊆ ({x,y} : Finset V) := by
        intro i mi
        simp; by_contra! g;exact ext _ mi g.1 g.2
      have q := card_le_card sub
      simp [e.ne] at q
      omega
    have := h.cap (free.strip.join hy.strip sep)
    omega
  have z3 : 3 ≤ #(low G A 0) := by
    by_contra! no
    have w : #(low G A 1) = 1 := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(low G A 1) by omega)
    have one : Strip G (low G A 1) 1 := by
      refine ⟨[x],by simp,rfl,by simp [hx],?_⟩
      intro i j hi hj g
      simp at hj
      omega
    have := h.cap (one.join hy.strip sep)
    omega
  have cl : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.Adj x y := by
    intro x mx y my ne
    rcases mem_union.mp mx with mx|mx <;> rcases mem_union.mp my with my|my
    · exact h.cl0 fr sz mx my ne z3
    · exact (h.cl1 fr sz my mx zd).symm
    · exact h.cl1 fr sz mx my zd
    · exact False.elim (ne (card_le_one.mp l1 _ mx _ my))
  have := h.smallClique cl
  refine ⟨show #D = 3 ∨ #D = 4 by omega, show #D + #(high G A 2) = 11 by omega, cl⟩

def Complete (G : SimpleGraph V) (D : Finset V) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.unique4 (h : Bad G) (cl : Complete G D) (sz : #D = 4)
    (xo : x ∉ D) (ma : a ∈ D) (mb : b ∈ D) (xa : G.Adj x a) (xb : G.Adj x b) :
    a = b := by
  by_contra ab
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < #(D \ {a,b}) by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff,ma,mb] : ({a,b} : Finset V) ⊆ D)]
    simp [sz,ab])
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hc hd
  apply h.stop xa (cl _ ma _ hc.1 (Ne.symm hc.2.1)) (cl _ hc.1 _ hd.1 cd)
    (cl _ hd.1 _ mb hd.2.2) xb.symm
  simp; grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noRich (h : Bad G) (ha : ∀ i ∈ A, G.Adj a i) (fr : Free G A)
    (sz : #A = 6) (rich : Rich G A a) (y5 : 5 ≤ #(high G A 2)) (big : 4 ≤ #(high G A 3)) : False := by
  let Y := high G A 2
  let D := low G A 0 ∪ low G A 1
  let L := Y \ high G A 3
  have sub : high G A 3 ⊆ Y := fun x hx =>
    high_iff.mpr ⟨(high_iff.mp hx).1, le_trans (by decide : 2 ≤ 3) (high_iff.mp hx).2⟩
  obtain ⟨fy,off,short⟩ := h.blocks ha sz rich
  obtain ⟨dc,tot,cl⟩ := h.outside fr sz fy off short y5
  change #D = 3 ∨ #D = 4 at dc
  change #D + #Y = 11 at tot
  change Complete G D at cl
  have lsize : #L = #Y - #(high G A 3) := card_sdiff_of_subset sub
  have dout {x} (m : x ∈ D) : x ∉ A ∧ x ∉ Y := by
    rcases mem_union.mp m with m|m <;> simp only [Y,high_iff,low_iff] at * <;> grind only
  have sep {i j x y} (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j)
      (mx : x ∈ Y) (my : y ∈ Y) (xy : x ≠ y) (ix : G.Adj i x) (jy : G.Adj j y) :
      Disjoint (N G A x) (N G A y) := by
    refine disjoint_left.mpr ?_
    intro p p₁ p₂
    obtain ⟨mp,xp⟩ := mem_filter.mp p₁
    obtain ⟨_,yp⟩ := mem_filter.mp p₂
    have oi := dout mi
    have oj := dout mj
    have ox := (high_iff.mp mx).1
    have oy := (high_iff.mp my).1
    apply h.stop ix xp yp.symm jy.symm (cl _ mj _ mi ij.symm)
    simp;grind only
  have force {i j k x y z} (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D) (ij : i ≠ j)
      (ik : i ≠ k) (jk : j ≠ k) (mx : x ∈ Y) (my : y ∈ Y) (mz : z ∈ Y)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (ix : G.Adj i x) (jy : G.Adj j y) (kz : G.Adj k z) : x ∈ L := by
    have d1 := sep mi mj ij mx my xy ix jy
    have d2 := sep mi mk ik mx mz xz ix kz
    have d3 := sep mj mk jk my mz yz jy kz
    have q := card_le_card (show N G A x ∪ N G A y ∪ N G A z ⊆ A from
      union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2,d3⟩),card_union_of_disjoint d1,sz] at q
    have dy : 2 ≤ #(N G A y) := (high_iff.mp my).2
    have dz : 2 ≤ #(N G A z) := (high_iff.mp mz).2
    refine mem_sdiff.mpr ⟨mx,fun e => ?_⟩
    have dx : 3 ≤ #(N G A x) := (high_iff.mp e).2
    omega
  rcases dc with dc|dc
  · have dd {i} (mi : i ∈ D) : 3 ≤ #(N G Y i) := h.ext8 fy (by change #Y = 8;omega) (dout mi).2
    have all {i j k} (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D)
        (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : N G Y i ⊆ L := by
      intro x hx
      obtain ⟨mx,ix⟩ := mem_filter.mp hx
      obtain ⟨y,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show #({x} : Finset V) < #(N G Y j) by rw [card_singleton];have := dd mj;omega)
      obtain ⟨hy,yx⟩ := hy
      obtain ⟨my,jy⟩ := mem_filter.mp hy
      have xy := (show y ≠ x from fun e => yx (by simp [e])).symm
      obtain ⟨z,hz,zn⟩ := exists_mem_notMem_of_card_lt_card
        (show #({x,y} : Finset V) < #(N G Y k) by simp [xy];have := dd mk; omega)
      simp only [mem_insert,mem_singleton,not_or] at zn
      obtain ⟨mz,kz⟩ := mem_filter.mp hz
      exact force mi mj mk ij ik jk mx my mz xy (Ne.symm zn.1) (Ne.symm zn.2) ix jy kz
    obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < #D by omega)
    have ei := all mi mj mk ij ik jk
    have ej := all mj mi mk ij.symm jk ik
    have ek := all mk mi mj ik.symm jk.symm ij
    have both {u v} (mu : u ∈ D) (mv : v ∈ D) (su : N G Y u ⊆ L)
        (sv : N G Y v ⊆ L) : 2 ≤ #(N G Y u ∩ N G Y v) := by
      have t := card_le_card (union_subset su sv)
      have b := card_union_add_card_inter (N G Y u) (N G Y v)
      have r := dd mu
      have q := dd mv
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(N G Y i ∩ N G Y j) from
      lt_of_lt_of_le (by decide : 0 < 2) (both mi mj ei ej))
    obtain ⟨y,hy,yn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(N G Y j ∩ N G Y k) by rw [card_singleton];exact both mj mk ej ek)
    have xy : x ≠ y := fun e => yn (by simp [e])
    obtain ⟨mx,ix⟩ := mem_filter.mp (mem_inter.mp hx).1
    obtain ⟨my,ky⟩ := mem_filter.mp (mem_inter.mp hy).2
    have jx := (mem_filter.mp (mem_inter.mp hx).2).2
    have jy := (mem_filter.mp (mem_inter.mp hy).1).2
    have oi := dout mi
    have oj := dout mj
    have ok := dout mk
    apply h.stop ix jx.symm jy ky.symm (cl _ mk _ mi ik.symm)
    simp;grind only
  have neq {i j x} (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) (mx : x ∈ Y)
      (ix : G.Adj i x) (jx : G.Adj j x) : False :=
    ij (h.unique4 cl dc (fun m => (dout m).2 mx) mi mj ix.symm jx.symm)
  let T := D.filter (fun i => 2 ≤ Six.d G Y i)
  have t : 2 < #T := by
    have c := card_filter_add_card_filter_not (s:=D) (fun i => 2 ≤ Six.d G Y i)
    by_contra! no
    change #T + _ = _ at c
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #(D.filter (fun i => ¬ 2 ≤ Six.d G Y i)) by omega)
    obtain ⟨mi,di⟩ := mem_filter.mp hi
    obtain ⟨mj,dj⟩ := mem_filter.mp hj
    exact h.ext7 fy (by change #Y = 7;omega) (dout mi).2 (dout mj).2 ij (Nat.le_of_lt_succ (lt_of_not_ge di)) (Nat.le_of_lt_succ (lt_of_not_ge dj))
      (fun _ mx => neq mi mj ij mx)
  have touch {i} (hi : i ∈ T) : ∃ x ∈ Y, G.Adj i x := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(N G Y i) from Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hi).2)
    exact ⟨x,mem_filter.mp hx⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp t
  obtain ⟨x,mx,ix⟩ := touch hi
  obtain ⟨y,my,jy⟩ := touch hj
  obtain ⟨z,mz,kz⟩ := touch hk
  have mi := (mem_filter.mp hi).1
  have mj := (mem_filter.mp hj).1
  have mk := (mem_filter.mp hk).1
  have xy : x ≠ y := fun e => neq mi mj ij mx ix (e.symm ▸ jy)
  have xz : x ≠ z := fun e => neq mi mk ik mx ix (e.symm ▸ kz)
  have yz : y ≠ z := fun e => neq mj mk jk my jy (e.symm ▸ kz)
  have lx := force mi mj mk ij ik jk mx my mz xy xz yz ix jy kz
  have ly := force mj mi mk ij.symm jk ik my mx mz xy.symm yz xz jy ix kz
  have lz := force mk mi mj ik.symm jk.symm ij mz mx my xz.symm yz.symm xy kz ix jy
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset V) < #(N G Y i) by rw [card_singleton];exact (mem_filter.mp hi).2)
  obtain ⟨mw,iw⟩ := mem_filter.mp hw
  have wx : w ≠ x := fun e => wn (by simp [e])
  have wy : w ≠ y := fun e => neq mi mj ij mw iw (e.symm ▸ jy)
  have wz : w ≠ z := fun e => neq mi mk ik mw iw (e.symm ▸ kz)
  have lw := force mi mj mk ij ik jk mw my mz wy wz yz iw jy kz
  have sz4 := card_le_card (show ({w,x,y,z} : Finset V) ⊆ L by simp [insert_subset_iff,lw,lx,ly,lz])
  simp [wx,wy,wz,xy,xz,yz] at sz4
  omega

def TriFree (G : SimpleGraph V) (S : Finset V) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False

def Thick (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ x ∈ S, 4 ≤ Six.d G S x

def Dense (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  5 ≤ #S ∧ 3 * #S ≤ edges G S + 5 ∧
  (#S = 10 → 26 ≤ edges G S ∨ ∃ x ∉ S, 2 ≤ Six.d G S x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.fiveCap (h : Bad G) (sz : #S = 5) : edges G S ≤ 9 := by
  by_contra! more
  have cl : Complete G S := by
    intro a ma b mb ab
    by_contra no
    have cut := split_edges G (singleton_subset_iff.mpr ma)
    rw [sum_singleton] at cut
    have z : edges G {a} = 0 := by simpa [pairs] using bound_edges G {a}
    have size : #(S \ {a}) = 4 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr ma),sz,card_singleton]
    have bound := bound_edges G (S \ {a})
    rw [size] at bound
    have deg : Six.d G (S \ {a}) a ≤ 3 := by
      have sb : N G (S \ {a}) a ⊆ (S \ {a}).erase b := by
        intro i mi
        obtain ⟨m,e⟩ := mem_filter.mp mi
        exact mem_erase.mpr ⟨fun eq => no (eq ▸ e),m⟩
      have t := card_le_card sb
      rw [card_erase_of_mem (by simp [mb,ab.symm] : b ∈ S \ {a}),size] at t
      exact t
    norm_num [pairs] at bound
    omega
  have := h.smallClique cl
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.core (h : Bad G) (many : 46 ≤ edges G univ) :
    ∃ S, Dense G S ∧ Thick G S ∧ (∀ T ⊆ S, #T < #S → Dense G T → False) := by
  classical
  let F := (univ : Finset V).powerset.filter (Dense G)
  have m : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by
    have a : #(univ : Finset V) = 17 := by simp [V]
    unfold Dense;omega⟩
  obtain ⟨S,hs,best⟩ := exists_min_image F Finset.card ⟨_,m⟩
  have dd := (mem_filter.mp hs).2
  have mn : ∀ T ⊆ S, #T < #S → Dense G T → False := fun T _ lt d =>
    Nat.not_le.mpr lt (best T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),d⟩))
  refine ⟨S,dd,?_,mn⟩
  obtain ⟨lo,hi,extra⟩ := dd
  have gt : 5 < #S := by
    by_contra! l
    have := h.fiveCap (show #S = 5 by omega)
    omega
  intro x mx
  by_contra! low
  have cut := split_edges G (singleton_subset_iff.mpr mx)
  rw [sum_singleton] at cut
  have z : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  have u : #(S \ {x}) = #S - 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr mx),card_singleton]
  have r := d_cut G S {x} x (singleton_subset_iff.mpr mx)
  apply mn _ sdiff_subset (by omega : #(S \ {x}) < #S)
  exact ⟨by omega,by omega,fun eq => or_iff_not_imp_left.mpr fun bad =>
    ⟨x,by simp,by omega⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nSub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    N G S x ⊆ S := filter_subset ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degreeBound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    Six.d G S x ≤ #S := card_le_card (nSub G S x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem TriFree.neigh (tf : TriFree G S) (ma : a ∈ S) : Free G (N G S a) := by
  intro i hi j hj
  obtain ⟨mi,ai⟩ := mem_filter.mp hi
  obtain ⟨mj,aj⟩ := mem_filter.mp hj
  exact tf _ ma _ mi _ mj ai aj
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem freeZero (fr : Free G A) : edges G A = 0 := by
  have q := hand G A
  have t : ∀ i ∈ A, Six.d G A i = 0 := by
    intro i hi
    unfold Six.d N
    simp [filter_eq_empty_iff.mpr (fr i hi)]
  rw [sum_eq_zero t] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem countTo (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (fr : Free G A) (s : A ⊆ S) (mx : ∀ i ∈ S, Six.d G S i ≤ n)
    (eq : B = S \ A) :
    edges G S + edges G B ≤ #B * n := by
  subst B
  have t := split_edges G s
  rw [freeZero fr, sum_cross] at t
  have r : (∑ i ∈ S \ A, Six.d G S i) ≤ ∑ _ ∈ S \ A, n :=
    sum_le_sum fun _ mi => mx _ (mem_sdiff.mp mi).1
  simp only [d_cut G S A _ s,sum_add_distrib,hand,sum_const,smul_eq_mul] at r
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.highDegree (h : Bad G) (tf : TriFree G S) (dd : Dense G S)
    (th : Thick G S) :
    (11 ≤ #S ∧ ∃ a ∈ S, 6 ≤ Six.d G S a) ∨
    (∃ A B, #A = 5 ∧ #B = 5 ∧ Disjoint A B ∧ Free G A ∧ Free G B ∧
      (∀ i ∈ A, ∀ j ∈ B, G.Adj i j) ∧
      ∃ x ∉ A ∪ B, 2 ≤ Six.d G (A ∪ B) x) := by
  obtain ⟨lo,hi,extra⟩ := dd
  obtain ⟨a,ma,mx⟩ := exists_max_image S (Six.d G S) (card_pos.mp (by omega))
  let A := N G S a
  let B := S \ A
  have s := nSub G S a
  have fr := tf.neigh ma
  have w : #A = Six.d G S a := rfl
  have r : #A + #B = #S := by
    dsimp [B,A]
    rw [card_sdiff_of_subset s]
    have := card_le_card s
    omega
  have l := th a ma
  have t := countTo G B fr s mx rfl
  have sm : (∑ i ∈ S, Six.d G S i) ≤ ∑ _ ∈ S, Six.d G S a :=
    sum_le_sum mx
  rw [hand,sum_const,smul_eq_mul] at sm
  by_cases size : 11 ≤ #S
  · left
    refine ⟨size,a,ma,?_⟩
    by_contra! nb
    have := Nat.mul_le_mul_left #S (show Six.d G S a ≤ 5 by omega)
    omega
  have k : #S = 10 ∧ #A = 5 ∧ #B = 5 ∧ edges G S = 25 := by
    have bound : #A ≤ 10 := by omega
    rw [← w] at t
    interval_cases #A <;> omega
  obtain ⟨ss,asize,bsize,ec⟩ := k
  have full : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j := by
    have all : ∀ i ∈ S, Six.d G S i = 5 := by
      intro i mi
      by_contra ne
      have est : (∑ j ∈ S.erase i, Six.d G S j) ≤ ∑ _ ∈ S.erase i, 5 :=
        sum_le_sum fun _ m => (mx _ (mem_erase.mp m).2).trans (by omega)
      rw [sum_const,smul_eq_mul,card_erase_of_mem mi] at est
      have g := add_sum_erase S (Six.d G S) mi
      rw [hand] at g
      have := mx _ mi
      omega
    intro i mi j mj
    have sub : N G S i ⊆ B := by
      intro k mk
      obtain ⟨mk,ik⟩ := mem_filter.mp mk
      exact mem_sdiff.mpr ⟨mk,fun m => fr _ mi _ m ik⟩
    have ee := eq_of_subset_of_card_le sub (show #B ≤ Six.d G S i by rw [all i (s mi),bsize])
    exact (mem_filter.mp (ee.symm ▸ mj : j ∈ N G S i)).2
  have fb : Free G B := by
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #A by omega)
    exact fun j mj k mk => tf _ (s mi) _ (mem_sdiff.mp mj).1 _ (mem_sdiff.mp mk).1
      (full _ mi _ mj) (full _ mi _ mk)
  right
  refine ⟨A,B,asize,bsize,disjoint_sdiff,fr,fb,full,?_⟩
  rw [show A ∪ B = S from union_sdiff_of_subset s]
  exact (extra ss).resolve_left (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.twoAnchors (h : Bad G) (sz : #A = 6) (fr : Free G A)
    (ha : ∀ i ∈ A, G.Adj a i) (hb : ∀ i ∈ A, G.Adj b i)
    (ab : a ≠ b) (na : ¬G.Adj a b) (y5 : 5 ≤ #(high G A 2)) (big : 4 ≤ #(high G A 3)) :
    False := by
  apply h.noRich ha fr sz _ y5 big
  intro i mi
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(A.erase i) by rw [card_erase_of_mem mi,sz];decide)
  obtain ⟨ji,mj⟩ := mem_erase.mp mj
  exact ⟨j,mj,b,fun e => (hb b e).ne rfl,ab,ji.symm,na,(hb i mi).symm,(hb j mj).symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.extra7 (h : Bad G) (fr : Free G A) (sz : #A = 7)
    (ss : 5 ≤ #B) (sb : Disjoint B A) :
    ∃ x ∈ B, 2 ≤ Six.d G A x := by
  by_contra! no
  have cl : Complete G B := by
    intro x hx y hy xy
    have xo := disjoint_left.mp sb hx
    have yo := disjoint_left.mp sb hy
    by_contra ne
    by_cases common : ∃ i ∈ A, G.Adj x i ∧ G.Adj y i
    · obtain ⟨i,mi,xi,yi⟩ := common
      have t : Strip G {x,i,y} 3 :=
        three (by simp : x ∈ ({x,i,y} : Finset V)) (by simp : i ∈ _) (by simp : y ∈ _)
          xi.ne yi.ne.symm xy ne
      have f : Free G (A.erase i) := fun _ m _ n => fr _ (mem_erase.mp m).2 _ (mem_erase.mp n).2
      have sep : Off G {x,i,y} (A.erase i) := by
        intro z mz j mj
        obtain ⟨ji,mj⟩ := mem_erase.mp mj
        have nx : ¬G.Adj x j := fun e => ji (card_le_one.mp
          (show #(N G A x) ≤ 1 from Nat.le_of_lt_succ (no x hx)) _ (mem_filter.mpr ⟨mj,e⟩)
          _ (mem_filter.mpr ⟨mi,xi⟩))
        have ny : ¬G.Adj y j := fun e => ji (card_le_one.mp
          (show #(N G A y) ≤ 1 from Nat.le_of_lt_succ (no y hy)) _ (mem_filter.mpr ⟨mj,e⟩)
          _ (mem_filter.mpr ⟨mi,yi⟩))
        have ni := fr _ mi _ mj
        simp only [mem_insert,mem_singleton] at mz
        grind only
      have q := h.cap (t.join f.strip sep)
      rw [card_erase_of_mem mi,sz] at q
      omega
    exact h.ext7 fr sz xo yo xy (Nat.le_of_lt_succ (no _ hx)) (Nat.le_of_lt_succ (no _ hy))
      (fun i mi xi yi => common ⟨i,mi,xi,yi⟩)
  have := h.smallClique cl
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.expand (h : Bad G) (fr : Free G A) (sz : #A = 6)
    (fy : Free G B) (bs : #B = 4) (full : ∀ y ∈ B, ∀ i ∈ A, G.Adj y i)
    (mz : z ∈ low G A 0) (touch : 2 ≤ Six.d G B z) : False := by
  let U := insert z A
  have za := (low_iff.mp mz).1
  have us : #U = 7 := by rw [card_insert_of_notMem za,sz]
  have fu : Free G U := by
    intro i mi j mj
    rcases mem_insert.mp mi with rfl|ri <;> rcases mem_insert.mp mj with rfl|rj
    · simp
    · exact nilN mz _ rj
    · exact fun e => nilN mz _ ri e.symm
    exact fr _ ri _ rj
  have q : #(univ \ (U ∪ B)) ≥ 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le U B
    omega
  obtain ⟨x,mx,dx⟩ := h.extra7 fu us q (disjoint_left.mpr fun _ m n =>
    (mem_sdiff.mp m).2 (mem_union_left _ n))
  obtain ⟨xu,xb⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp mx).2)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #(N G U x) from dx)
  obtain ⟨mi,xi⟩ := mem_filter.mp hi
  obtain ⟨mj,xj⟩ := mem_filter.mp hj
  obtain ⟨T,ijT,tu,ts⟩ := exists_subsuperset_card_eq
    (show ({i,j} : Finset V) ⊆ U by simp [insert_subset_iff,mi,mj])
    (by simp [ij] : #({i,j} : Finset V) ≤ 6) (by omega : 6 ≤ #U)
  have ft : Free G T := fun _ m _ n => fu _ (tu m) _ (tu n)
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < #(N G B z) from touch)
  have anch {a} (m : a ∈ N G B z) : ∀ i ∈ T, G.Adj a i := by
    obtain ⟨ma,za⟩ := mem_filter.mp m
    intro i mi
    rcases mem_insert.mp (tu mi) with rfl|n
    · exact za.symm
    exact full _ ma _ n
  have hi3 : B ⊆ high G T 3 := by
    intro y my
    have sub : T.erase z ⊆ N G T y := by
      intro w mw
      obtain ⟨wz,mt⟩ := mem_erase.mp mw
      exact mem_filter.mpr ⟨mt,full _ my _ ((mem_insert.mp (tu mt)).resolve_left wz)⟩
    have t : 3 ≤ #(N G T y) :=
      le_trans (by have := pred_card_le_card_erase (s:=T) (a:=z);omega) (card_le_card sub)
    refine high_iff.mpr ⟨?_,t⟩
    intro m
    obtain ⟨w,mw⟩ := card_pos.mp (show 0 < #(N G T y) by omega)
    exact ft _ m _ (mem_filter.mp mw).1 (mem_filter.mp mw).2
  have hi2 : insert x B ⊆ high G T 2 := by
    intro y my
    rcases mem_insert.mp my with rfl|m
    · exact high_iff.mpr ⟨fun e => xu (tu e),one_lt_card.mpr
        ⟨i,mem_filter.mpr ⟨ijT (by simp),xi⟩,j,mem_filter.mpr ⟨ijT (by simp),xj⟩,ij⟩⟩
    obtain ⟨o,d⟩ := high_iff.mp (hi3 m)
    exact high_iff.mpr ⟨o,by omega⟩
  apply h.twoAnchors ts ft (anch ma) (anch mb) ab (fy _ (mem_filter.mp ma).1 _ (mem_filter.mp mb).1)
  · have := card_le_card hi2
    rw [card_insert_of_notMem xb,bs] at this
    exact this
  exact le_trans bs.ge (card_le_card hi3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.tfLarge (h : Bad G) (tf : TriFree G S) (th : Thick G S) (sz : 11 ≤ #S)
    (ma : a ∈ S) (large : 6 ≤ Six.d G S a) : False := by
  obtain ⟨A,sa,asize⟩ := exists_subset_card_eq (show 6 ≤ #(N G S a) from large)
  have sub : A ⊆ S := sa.trans (nSub G S a)
  have full : ∀ i ∈ A, G.Adj a i := fun _ m => (mem_filter.mp (sa m)).2
  have fr : Free G A := fun _ m _ n => tf.neigh ma _ (sa m) _ (sa n)
  let Z := S ∩ low G A 0
  let Y := S ∩ high G A 2
  have zl : #Z ≤ 2 := by
    by_contra! big
    obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp big
    have zb : 3 ≤ #(low G A 0) := le_trans big (card_le_card inter_subset_right)
    have cl {x y} (u : x ∈ Z) (v : y ∈ Z) (ne : x ≠ y) :=
      h.cl0 fr asize (mem_inter.mp u).2 (mem_inter.mp v).2 ne zb
    exact tf _ (mem_inter.mp mi).1 _ (mem_inter.mp mj).1 _ (mem_inter.mp mk).1
      (cl mi mj ij) (cl mi mk ik) (cl mj mk jk)
  have da : Six.d G A a = 6 := by unfold Six.d N; rwa [filter_true_of_mem full]
  have nz {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : ∃ i ∈ A, G.Adj x i := by
    have dx : Six.d G A x ≠ 0 := fun e => nx (mem_inter.mpr ⟨mx,low_iff.mpr ⟨xo,e⟩⟩)
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #(N G A x) from Nat.pos_of_ne_zero dx)
    exact ⟨i,mem_filter.mp mi⟩
  have cut {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : N G S x ⊆ N G A x ∪ Z := by
    obtain ⟨i,mi,xi⟩ := nz mx xo nx
    intro y my
    obtain ⟨my,xy⟩ := mem_filter.mp my
    by_cases m : y ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨m,xy⟩)
    refine mem_union_right _ ?_
    by_contra no
    obtain ⟨j,mj,yj⟩ := nz my m no
    have xa : x ≠ a := fun e => tf _ ma _ my _ (sub mj) (e ▸ xy) (full _ mj) yj
    have ya : y ≠ a := fun e => tf _ ma _ mx _ (sub mi) (e ▸ xy.symm) (full _ mi) xi
    have eq := h.same full xo m xy xa ya mi mj xi yj
    exact tf _ mx _ my _ (sub mi) xy xi (eq.symm ▸ yj)
  have cover {x} (mx : x ∈ S) (xo : x ∉ A) (nx : x ∉ Z) : x ∈ Y := by
    have q := (th x mx).trans ((card_le_card (cut mx xo nx)).trans (card_union_le ..))
    exact mem_inter.mpr ⟨mx,high_iff.mpr ⟨xo,show 2 ≤ #(N G A x) by omega⟩⟩
  have iY {i} (mi : i ∈ A) : N G S i ⊆ Y := by
    intro x m
    obtain ⟨mx,ix⟩ := mem_filter.mp m
    exact cover mx (fun m => fr i mi x m ix) (fun m => nilN (mem_inter.mp m).2 i mi ix.symm)
  have rich : Rich G A a := by
    intro i mi
    obtain ⟨x,mx,xa⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a} : Finset V) < #(N G S i) by rw [card_singleton];have := th i (sub mi);unfold Six.d at this;omega)
    obtain ⟨xo,dx⟩ := high_iff.mp (mem_inter.mp (iY mi mx)).2
    obtain ⟨j,mj,ji⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i} : Finset V) < #(N G A x) by rw [card_singleton];exact dx)
    obtain ⟨ms,ix⟩ := mem_filter.mp mx
    obtain ⟨mj,xj⟩ := mem_filter.mp mj
    exact ⟨j,mj,x,xo,fun e => xa (by simp [e]),fun e => ji (by simp [e]),
      fun e => tf _ ma _ (sub mi) _ ms (full _ mi) e ix,ix,xj.symm⟩
  obtain ⟨fy,sep,short⟩ := h.blocks full asize rich
  have fy' : Free G Y := fun _ m _ n => fy _ (mem_inter.mp m).2 _ (mem_inter.mp n).2
  have xZ {x} (mx : x ∈ Y) : x ∉ Z := by
    intro m
    have := (low_iff.mp (mem_inter.mp m).2).2
    have := (high_iff.mp (mem_inter.mp mx).2).2
    omega
  by_cases big : 5 ≤ #Y
  · have g := big.trans (card_le_card (show Y ⊆ high G A 2 from inter_subset_right))
    obtain ⟨_,_,cl⟩ := h.outside fr asize fy sep short g
    have incl : Y ⊆ high G A 3 := by
      intro y my
      obtain ⟨sm,hy⟩ := mem_inter.mp my
      have yo := (high_iff.mp hy).1
      have one : #(N G Z y) ≤ 1 := by
        refine card_le_one.mpr ?_
        intro i mi j mj
        by_contra ne
        obtain ⟨mi,yi⟩ := mem_filter.mp mi
        obtain ⟨mj,yj⟩ := mem_filter.mp mj
        exact tf _ sm _ (mem_inter.mp mi).1 _ (mem_inter.mp mj).1 yi yj
          (cl _ (mem_union_left _ (mem_inter.mp mi).2) _ (mem_union_left _ (mem_inter.mp mj).2) ne)
      have incl : N G S y ⊆ N G A y ∪ N G Z y := by
        intro i mi
        exact (mem_union.mp (cut sm yo (xZ my) mi)).elim (mem_union_left _)
          (fun e => mem_union_right _ (mem_filter.mpr ⟨e,(mem_filter.mp mi).2⟩))
      have b := (th y sm).trans ((card_le_card incl).trans (card_union_le ..))
      exact high_iff.mpr ⟨yo,show 3 ≤ #(N G A y) by omega⟩
    exact h.noRich full fr asize rich g (le_trans (by omega : 4 ≤ #Y) (card_le_card incl))
  have all : ∀ y ∈ Y, ∀ i ∈ A, G.Adj y i := by
    intro y my i mi
    have eq := eq_of_subset_of_card_le (iY mi) (by
      have t : 4 ≤ #(N G S i) := th i (sub mi)
      omega)
    exact (mem_filter.mp (eq.symm ▸ my : y ∈ N G S i)).2.symm
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #A by omega)
  have ys : #Y = 4 := by
    have := (th i (sub mi)).trans (card_le_card (iY mi))
    omega
  obtain ⟨z,mz,no⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ Y) < #S by
    have := card_union_le A Y;omega)
  obtain ⟨za,zy⟩ := not_or.mp (mt mem_union.mpr no)
  have z0 : z ∈ Z := Classical.byContradiction fun e => zy (cover mz za e)
  have subz : N G S z ⊆ N G Y z ∪ Z := by
    intro x m
    obtain ⟨mx,zx⟩ := mem_filter.mp m
    by_cases u : x ∈ Z
    · exact mem_union_right _ u
    exact mem_union_left _ (mem_filter.mpr
      ⟨cover mx (fun e => nilN (mem_inter.mp z0).2 _ e zx) u,zx⟩)
  have := (th z mz).trans ((card_le_card subz).trans (card_union_le ..))
  exact h.expand fr asize fy' ys all (mem_inter.mp z0).2 (show 2 ≤ #(N G Y z) by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.extend55 (h : Bad G) (sa : #A = 5) (sb : #B = 5) (dis : Disjoint A B)
    (fa : Free G A) (fb : Free G B) (full : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j)
    (xo : x ∉ A ∪ B) (dx : 2 ≤ Six.d G B x) : False := by
  obtain ⟨xa,xb⟩ := not_or.mp (mt mem_union.mpr xo)
  have size : #(insert x A) = 6 := by rw [card_insert_of_notMem xa,sa]
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp (show 1 < #(N G B x) from dx)
  obtain ⟨ma,ax⟩ := mem_filter.mp ma
  obtain ⟨mb,bx⟩ := mem_filter.mp mb
  have non : ∀ i ∈ A, ¬G.Adj x i := by
    intro i mi xi
    obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(A.erase i) by rw [card_erase_of_mem mi,sa];decide)
    obtain ⟨ji,mj⟩ := mem_erase.mp mj
    apply h.stop xi (full _ mi _ ma) (full _ mj _ ma).symm (full _ mj _ mb) bx.symm
    have ia := (full _ mi _ ma).ne
    have ib := (full _ mi _ mb).ne
    have ja := (full _ mj _ ma).ne
    have jb := (full _ mj _ mb).ne
    simp;grind only
  have f : Free G (insert x A) := by
    intro i mi j mj
    rcases mem_insert.mp mi with rfl|ri <;> rcases mem_insert.mp mj with rfl|rj
    · simp
    · exact non _ rj
    · exact fun e => non _ ri e.symm
    exact fa _ ri _ rj
  have anchor {y} (my : y ∈ B) (xy : G.Adj x y) : ∀ i ∈ insert x A, G.Adj y i := by
    intro i mi
    rcases mem_insert.mp mi with rfl|m
    · exact xy.symm
    exact (full _ m _ my).symm
  have hit (k : ℕ) (hk : k ≤ 5) : 5 ≤ #(high G (insert x A) k) := by
    apply le_trans sb.ge
    apply card_le_card
    intro y my
    refine high_iff.mpr ⟨?_,le_trans (hk.trans sa.ge) (card_le_card ?_)⟩
    · intro e; rcases mem_insert.mp e with rfl|mi
      · exact xb my
      exact disjoint_left.mp dis mi my
    exact fun i mi => mem_filter.mpr ⟨mem_insert_of_mem mi,(full i mi y my).symm⟩
  exact h.twoAnchors size f (anchor ma ax) (anchor mb bx) ab (fb _ ma _ mb)
    (hit 2 (by decide)) (le_trans (by decide : 4 ≤ 5) (hit 3 (by decide)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.tf (h : Bad G) (tf : TriFree G S) (dd : Dense G S) (th : Thick G S) : False := by
  rcases h.highDegree tf dd th with ⟨sz,a,ma,la⟩ | ⟨A,B,sa,sb,dis,fa,fb,full,x,xo,dx⟩
  · exact h.tfLarge tf th sz ma la
  rw [d_union G A B x dis] at dx
  by_cases l : 2 ≤ Six.d G B x
  · exact h.extend55 sa sb dis fa fb full xo l
  by_cases r : 2 ≤ Six.d G A x
  · rw [union_comm] at xo
    exact h.extend55 sb sa dis.symm fb fa (fun _ m _ n => (full _ n _ m).symm) xo r
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < #(N G A x) from show 0 < Six.d G A x by omega)
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < #(N G B x) from show 0 < Six.d G B x by omega)
  obtain ⟨ma,xa⟩ := mem_filter.mp ma
  obtain ⟨mb,xb⟩ := mem_filter.mp mb
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < #(A.erase a) by rw [card_erase_of_mem ma,sa];decide)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < #(B.erase b) by rw [card_erase_of_mem mb,sb];decide)
  obtain ⟨ia,mi⟩ := mem_erase.mp mi
  obtain ⟨jb,mj⟩ := mem_erase.mp mj
  obtain ⟨ox,oy⟩ := not_or.mp (mt mem_union.mpr xo)
  have ab := (full _ ma _ mb).ne
  have aj := (full _ ma _ mj).ne
  have ib := (full _ mi _ mb).ne
  have ij := (full _ mi _ mj).ne
  apply h.stop xa (full _ ma _ mj) (full _ mi _ mj).symm (full _ mi _ mb) xb.symm
  simp;grind only

structure Hub (G : SimpleGraph V) (S D : Finset V) : Prop where
  sub : D ⊆ S
  unique : ∀ {x i j}, x ∈ S \ D → i ∈ D → j ∈ D → G.Adj i x → G.Adj j x → i = j
  via : ∀ {i j}, i ∈ D → j ∈ D → i ≠ j → ∃ k ∈ D, G.Adj i k ∧ G.Adj j k

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (i : V) :=
  N G (S \ D) i

def zone (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (i : V) :=
  (S \ D).filter (fun z => ∃ x ∈ fan G S D i, z = x ∨ G.Adj x z)

variable {i j k w : V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem fanSub : fan G S D i ⊆ zone G S D i :=
  fun x m => mem_filter.mpr ⟨(mem_filter.mp m).1,x,m,Or.inl rfl⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.size (r : Hub G S D) (th : Thick G S) (mi : i ∈ D)
    (q : Six.d G D i ≤ n) : 4 - n ≤ #(fan G S D i) := by
  have a := th i (r.sub mi)
  have b := d_cut G S D i r.sub
  change 4 - n ≤ Six.d G (S \ D) i
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.off (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) :
    Off G (fan G S D i) (fan G S D j) := by
  obtain ⟨k,mk,ik,jk⟩ := r.via mi mj ij
  intro x mx y my
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  obtain ⟨oy,jy⟩ := mem_filter.mp my
  have ne : x ≠ y := fun e => ij (r.unique ox mi mj ix (e.symm ▸ jy))
  refine ⟨ne,?_⟩
  intro xy
  have nx := (mem_sdiff.mp ox).2
  have ny := (mem_sdiff.mp oy).2
  have ie := ik.ne
  have je := jk.ne
  apply h.stop ix xy jy.symm jk ik.symm
  simp;grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.apart (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (ij : i ≠ j) :
    Disjoint (zone G S D i) (fan G S D j) := by
  refine disjoint_left.mpr ?_
  intro z mz nz
  obtain ⟨x,mx,e⟩ := (mem_filter.mp mz).2
  exact e.elim (fun t => (r.off h mi mj ij _ mx _ nz).1 t.symm) (r.off h mi mj ij _ mx _ nz).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.split (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D)
    (ij : G.Adj i j) : Disjoint (zone G S D i) (zone G S D j) := by
  refine disjoint_left.mpr ?_
  intro z mz nz
  obtain ⟨x,mx,ex⟩ := (mem_filter.mp mz).2
  obtain ⟨y,my,ey⟩ := (mem_filter.mp nz).2
  have zx : z ≠ x := fun e => disjoint_left.mp (r.apart h mj mi ij.ne.symm) nz (e.symm ▸ mx)
  have zy : z ≠ y := fun e => disjoint_left.mp (r.apart h mi mj ij.ne) mz (e.symm ▸ my)
  have xy := (r.off h mi mj ij.ne _ mx _ my).1
  have ox := (mem_sdiff.mp (mem_filter.mp mx).1).2
  have oy := (mem_sdiff.mp (mem_filter.mp my).1).2
  have oz := (mem_sdiff.mp (mem_filter.mp mz).1).2
  have ne := ij.ne
  apply h.stop ij (mem_filter.mp my).2 (ey.resolve_left zy) (ex.resolve_left zx).symm
    (mem_filter.mp mx).2.symm
  simp;grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large (r : Hub G S D) (th : Thick G S) (mi : i ∈ D) (mx : x ∈ fan G S D i) :
    4 ≤ #(insert x (N G (S \ D) x)) ∧ insert x (N G (S \ D) x) ⊆ zone G S D i := by
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  have q : #(N G D x) ≤ 1 := by
    apply card_le_one.mpr
    intro a ma b mb
    exact r.unique ox (mem_filter.mp ma).1 (mem_filter.mp mb).1 (mem_filter.mp ma).2.symm
      (mem_filter.mp mb).2.symm
  have size := th x (mem_sdiff.mp ox).1
  rw [d_cut G S D x r.sub] at size
  change Six.d G D x ≤ 1 at q
  constructor
  · rw [card_insert_of_notMem (by simp [N] : x ∉ N G (S \ D) x)]
    change 4 ≤ Six.d G (S \ D) x + 1
    omega
  intro z mz
  rcases mem_insert.mp mz with rfl|m
  · exact fanSub mx
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,x,mx,Or.inr (mem_filter.mp m).2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large4 (r : Hub G S D) (th : Thick G S) (mi : i ∈ D) (q : Six.d G D i ≤ 3) :
    4 ≤ #(zone G S D i) := by
  obtain ⟨x,mx⟩ := card_pos.mp (r.size th mi q)
  obtain ⟨a,b⟩ := r.large th mi mx
  exact a.trans (card_le_card b)

def Single (G : SimpleGraph V) (S : Finset V) :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∀ x ∈ S, ∀ y ∈ S,
    G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.large5 (r : Hub G S D) (th : Thick G S) (mi : i ∈ D)
    (q : Six.d G D i ≤ 2) (one : Single G S) : 5 ≤ #(zone G S D i) := by
  obtain ⟨x,mx,y,my,xy⟩ := one_lt_card.mp (r.size th mi q)
  by_contra! no
  have f {w} (mw : w ∈ fan G S D i) : insert w (N G (S \ D) w) = zone G S D i := by
    obtain ⟨p,s⟩ := r.large th mi mw
    exact eq_of_subset_of_card_le s (by omega)
  have adj {w z} (mw : w ∈ fan G S D i) (mz : z ∈ zone G S D i) (wz : w ≠ z) :
      G.Adj w z := by
    rw [← f mw] at mz
    exact (mem_filter.mp ((mem_insert.mp mz).resolve_left wz.symm)).2
  have lb := (r.large th mi mx).1
  rw [f mx] at lb
  obtain ⟨z,mz,zn⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,y} : Finset V) < #(zone G S D i) by simp [xy];omega)
  simp only [mem_insert,mem_singleton,not_or] at zn
  obtain ⟨ms,zo⟩ := mem_sdiff.mp (mem_filter.mp mz).1
  have xs := (mem_sdiff.mp (mem_filter.mp mx).1).1
  have ys := (mem_sdiff.mp (mem_filter.mp my).1).1
  have id := one _ xs _ ys (adj mx (fanSub my) xy) _ (r.sub mi) _ ms
    (mem_filter.mp mx).2.symm (mem_filter.mp my).2.symm (adj mx mz (Ne.symm zn.1))
    (adj my mz (Ne.symm zn.2))
  exact zo (id ▸ mi)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Hub.count (r : Hub G S D) (h : Bad G) (mi : i ∈ D) (mj : j ∈ D) (mk : k ∈ D)
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k)
    (extra : U ⊆ S \ D) (di : Disjoint (zone G S D i) U)
    (dj : Disjoint (zone G S D j) U) (dk : Disjoint (zone G S D k) U) :
    #D + #(zone G S D i) + #(zone G S D j) + #(zone G S D k) + #U ≤ 17 := by
  have ds (i : V) : Disjoint D (zone G S D i) :=
    disjoint_left.mpr fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 m
  have du : Disjoint D U := disjoint_left.mpr fun _ m n => (mem_sdiff.mp (extra n)).2 m
  have e := card_le_univ (D ∪ zone G S D i ∪ zone G S D j ∪ zone G S D k ∪ U)
  rw [card_union_of_disjoint (by simp only [disjoint_union_left];exact ⟨⟨⟨du,di⟩,dj⟩,dk⟩),
      card_union_of_disjoint (by simp only [disjoint_union_left]
                                 exact ⟨⟨ds k,r.split h mi mk ik⟩,r.split h mj mk jk⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨ds j,r.split h mi mj ij⟩),
      card_union_of_disjoint (ds i),Fintype.card_fin] at e
  exact e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degreeLess (G : SimpleGraph V) [DecidableRel G.Adj] (mi : i ∈ D) :
    Six.d G D i ≤ #D - 1 := by
  rw [← card_erase_of_mem mi]
  apply card_le_card
  intro j mj
  exact mem_erase.mpr ⟨(mem_filter.mp mj).2.ne.symm,(mem_filter.mp mj).1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noQuad (h : Bad G) (th : Thick G S) (s : D ⊆ S) (sz : #D = 4)
    (cl : Complete G D) : False := by
  have r : Hub G S D := by
    refine ⟨s,fun mx mi mj e f => h.unique4 cl sz (mem_sdiff.mp mx).2 mi mj e.symm f.symm,?_⟩
    intro i j mi mj ij
    obtain ⟨k,mk,no⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,j} : Finset V) < #D by simp [ij,sz])
    simp only [mem_insert,mem_singleton,not_or] at no
    exact ⟨k,mk,cl _ mi _ mk (Ne.symm no.1),cl _ mj _ mk (Ne.symm no.2)⟩
  obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < #D by omega)
  obtain ⟨w,mw,no⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j,k} : Finset V) < #D by simp [ij,ik,jk,sz])
  simp only [mem_insert,mem_singleton,not_or] at no
  have t := r.count h mi mj mk (cl _ mi _ mj ij) (cl _ mi _ mk ik) (cl _ mj _ mk jk)
    (show zone G S D w ⊆ S \ D from filter_subset ..)
    (r.split h mi mw (cl _ mi _ mw (Ne.symm no.1)))
    (r.split h mj mw (cl _ mj _ mw (Ne.symm no.2.1)))
    (r.split h mk mw (cl _ mk _ mw (Ne.symm no.2.2)))
  have b {x} (mx : x ∈ D) := r.large4 th mx ((degreeLess G mx).trans (by omega))
  have := b mi
  have := b mj
  have := b mk
  have := b mw
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.noSingle (h : Bad G) (th : Thick G S) (one : Single G S)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    False := by
  let D : Finset V := {a,b,c}
  have sz : #D = 3 := by simp [D,ab.ne,ac.ne,bc.ne]
  have sub : D ⊆ S := by simp [D,insert_subset_iff,ma,mb,mc]
  have cl : Complete G D := by
    intro i mi j mj ij
    simp only [D,mem_insert,mem_singleton] at mi mj
    have := ab.symm
    have := ac.symm
    have := bc.symm
    grind only
  have r : Hub G S D := by
    have via : ∀ {i j}, i ∈ D → j ∈ D → i ≠ j → ∃ k ∈ D, G.Adj i k ∧ G.Adj j k := by
      intro i j mi mj ij
      obtain ⟨k,mk,no⟩ := exists_mem_notMem_of_card_lt_card
        (show #({i,j} : Finset V) < #D by simp [ij,sz])
      simp only [mem_insert,mem_singleton,not_or] at no
      exact ⟨k,mk,cl _ mi _ mk (Ne.symm no.1),cl _ mj _ mk (Ne.symm no.2)⟩
    refine ⟨sub,?_,via⟩
    intro x i j mx mi mj ix jx
    by_contra ij
    obtain ⟨k,mk,ik,jk⟩ := via mi mj ij
    have eq := one _ (sub mi) _ (sub mj) (cl _ mi _ mj ij) _ (mem_sdiff.mp mx).1 _ (sub mk) ix jx ik jk
    exact (mem_sdiff.mp mx).2 (eq.symm ▸ mk)
  have t := r.count h (by simp [D] : a ∈ D) (by simp [D] : b ∈ D) (by simp [D] : c ∈ D)
    ab ac bc (empty_subset _) (by simp) (by simp) (by simp)
  have bnd {x} (mx : x ∈ D) := r.large5 th mx ((degreeLess G mx).trans (by omega)) one
  have := bnd (show a ∈ D by simp [D])
  have := bnd (show b ∈ D by simp [D])
  have := bnd (show c ∈ D by simp [D])
  omega

structure Book (G : SimpleGraph V) (S D P : Finset V) (a b : V) : Prop where
  r : Hub G S D
  shape : D = insert a (insert b P)
  ab : G.Adj a b
  both : ∀ i ∈ P, G.Adj a i ∧ G.Adj b i
  fr : Free G P

variable {P : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.book (h : Bad G) (th : Thick G S) (ma : a ∈ S) (mb : b ∈ S)
    (ab : G.Adj a b) (sz : 2 ≤ #(N G S a ∩ N G S b)) :
    Book G S (insert a (insert b (N G S a ∩ N G S b))) (N G S a ∩ N G S b) a b := by
  let P := N G S a ∩ N G S b
  let D := insert a (insert b P)
  have sub : P ⊆ S := fun _ m => (mem_filter.mp (mem_inter.mp m).1).1
  have both : ∀ i ∈ P, G.Adj a i ∧ G.Adj b i := fun _ m =>
    ⟨(mem_filter.mp (mem_inter.mp m).1).2,(mem_filter.mp (mem_inter.mp m).2).2⟩
  have fr : Free G P := by
    intro i mi j mj ij
    obtain ⟨ai,bi⟩ := both i mi
    obtain ⟨aj,bj⟩ := both j mj
    apply h.noQuad th (show ({a,b,i,j} : Finset V) ⊆ S by
      simp [insert_subset_iff,ma,mb,sub mi,sub mj])
      (by simp [ab.ne,ai.ne,bi.ne,aj.ne,bj.ne,ij.ne])
    intro x mx y my xy
    simp only [mem_insert,mem_singleton] at mx my
    have := ab.symm
    have := ai.symm
    have := aj.symm
    have := bi.symm
    have := bj.symm
    have := ij.symm
    grind only
  have ds : D ⊆ S := insert_subset ma (insert_subset mb sub)
  have an : a ∉ P := fun m => ((both a m).1.ne rfl)
  have bn : b ∉ P := fun m => ((both b m).2.ne rfl)
  have ma' : a ∈ D := mem_insert_self ..
  have mb' : b ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have ps : P ⊆ D := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  refine ⟨⟨ds,?_,?_⟩,rfl,ab,both,fr⟩
  · intro x i j mx mi mj ix jx
    obtain ⟨xm,xo⟩ := mem_sdiff.mp mx
    have xa : x ≠ a := fun e => xo (e.symm ▸ ma')
    have xb : x ≠ b := fun e => xo (e.symm ▸ mb')
    have xp : x ∉ P := fun m => xo (ps m)
    have no : G.Adj a x → G.Adj b x → False := fun ax bx =>
      xp (mem_inter.mpr ⟨mem_filter.mpr ⟨xm,ax⟩,mem_filter.mpr ⟨xm,bx⟩⟩)
    have same {i j} (mi : i ∈ P) (mj : j ∈ P) (ix : G.Adj i x) (jx : G.Adj j x) : i = j := by
      by_contra ne
      have e := ab.ne
      apply h.stop ix jx.symm (both j mj).1.symm ab (both i mi).2
      simp;grind only
    have side {i} (mi : i ∈ P) (ix : G.Adj i x) : ¬G.Adj a x ∧ ¬G.Adj b x := by
      obtain ⟨j,mj,ji⟩ := exists_mem_notMem_of_card_lt_card
        (show #({i} : Finset V) < #P by rw [card_singleton];exact sz)
      have ne : j ≠ i := fun e => ji (by simp [e])
      have e := ab.ne
      constructor
      · intro ax
        apply h.stop ax ix.symm (both i mi).2.symm (both j mj).2 (both j mj).1.symm
        simp;grind only
      intro bx
      apply h.stop bx ix.symm (both i mi).1.symm (both j mj).1 (both j mj).2.symm
      simp;grind only
    simp only [D,mem_insert] at mi mj
    rcases mi with rfl|rfl|u <;> rcases mj with rfl|rfl|v
    · rfl
    · exact (no ix jx).elim
    · exact ((side v jx).1 ix).elim
    · exact (no jx ix).elim
    · rfl
    · exact ((side v jx).2 ix).elim
    · exact ((side u ix).1 jx).elim
    · exact ((side u ix).2 jx).elim
    exact same u v ix jx
  intro i j mi mj ij
  obtain ⟨k,mk⟩ := card_pos.mp (show 0 < #P from Nat.lt_of_lt_of_le (by decide : 0 < 2) sz)
  simp only [D,mem_insert] at mi mj
  rcases mi with rfl|rfl|u <;> rcases mj with rfl|rfl|v
  · contradiction
  · exact ⟨k,ps mk,both k mk⟩
  · exact ⟨b,mb',ab,(both _ v).2.symm⟩
  · exact ⟨k,ps mk,(both k mk).2,(both k mk).1⟩
  · contradiction
  · exact ⟨a,ma',ab.symm,(both _ v).1.symm⟩
  · exact ⟨b,mb',(both _ u).2.symm,ab⟩
  · exact ⟨a,ma',(both _ u).1.symm,ab.symm⟩
  exact ⟨a,ma',(both _ u).1.symm,(both _ v).1.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.flip (p : Book G S D P a b) : Book G S D P b a :=
  ⟨p.r,p.shape.trans (insert_comm ..),p.ab.symm,fun _ m => (p.both _ m).symm,p.fr⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.ma (p : Book G S D P a b) : a ∈ D := p.shape.symm ▸ mem_insert_self ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.out (p : Book G S D P a b) : a ∉ P := fun m => (p.both _ m).1.ne rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.inc (p : Book G S D P a b) : P ⊆ D := by
  rw [p.shape]
  exact fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.card (p : Book G S D P a b) : #D = #P + 2 := by
  rw [p.shape,card_insert_of_notMem (by simp [p.ab.ne,p.out] : a ∉ insert b P),
    card_insert_of_notMem p.flip.out]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem Book.two (p : Book G S D P a b) (th : Thick G S) (mi : i ∈ P) :
    2 ≤ #(fan G S D i) := by
  apply p.r.size th (p.inc mi) (n:=2)
  have s : N G D i ⊆ {a,b} := by
    intro j m
    obtain ⟨mj,ij⟩ := mem_filter.mp m
    rw [p.shape] at mj
    simp only [mem_insert,mem_singleton] at mj ⊢
    exact mj.imp_right fun r => r.resolve_right fun e => p.fr _ mi _ e ij
  exact (card_le_card s).trans (by simp [p.ab.ne])
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.clear (p : Book G S D P a b) (mi : i ∈ P) :
    Off G (fan G S D i) {a,b} := by
  intro x mx y my
  obtain ⟨ox,ix⟩ := mem_filter.mp mx
  have my' : y ∈ D := (show ({a,b} : Finset V) ⊆ D by simp [insert_subset_iff,p.ma,p.flip.ma]) my
  refine ⟨fun e => (mem_sdiff.mp ox).2 (e.symm ▸ my'),?_⟩
  intro xy
  have eq := p.r.unique ox (p.inc mi) my' ix xy.symm
  have out : y ∉ P := by
    rcases mem_insert.mp my with t|t
    · exact t.symm ▸ p.out
    exact (mem_singleton.mp t).symm ▸ p.flip.out
  exact out (eq ▸ mi)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.addSize (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : Strip G (fan G S D i) n) (t : Strip G U m) (oi : Off G (fan G S D i) U)
    (oj : Off G (fan G S D j) U) (ok : Off G (fan G S D k) U) : n + 2 + 2 + m ≤ 8 := by
  have r := p.r.off h (p.inc mi) (p.inc mj) ij
  have q := p.r.off h (p.inc mi) (p.inc mk) ik
  have z := p.r.off h (p.inc mj) (p.inc mk) jk
  have w := (pair (p.two th mk)).join t ok
  have v := (pair (p.two th mj)).join w (z.union oj)
  have := h.cap (s.join v (r.union (q.union oi)))
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.smallFan (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    #(fan G S D i) ≤ 2 := by
  by_contra! big
  have cl : Complete G (fan G S D i) := by
    apply h.clique _ big
    intro st
    have := p.addSize h th mi mj mk ij ik jk st
      (Erdos556.Pentagon.two (by simp : a ∈ ({a,b} : Finset V)) (by simp) p.ab.ne)
      (p.clear mi) (p.clear mj) (p.clear mk)
    omega
  obtain ⟨x,mx,y,my,z,mz,xy,xz,yz⟩ := two_lt_card.mp big
  have fs : fan G S D i ⊆ S := fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have ix := (mem_filter.mp mx).2
  have iy := (mem_filter.mp my).2
  have iz := (mem_filter.mp mz).2
  have sub : ({i,x,y,z} : Finset V) ⊆ S := by
    simp [insert_subset_iff,p.r.sub (p.inc mi),fs mx,fs my,fs mz]
  apply h.noQuad th sub (by simp [ix.ne,iy.ne,iz.ne,xy,xz,yz])
  intro u mu v mv uv
  have xy' := cl _ mx _ my xy
  have xz' := cl _ mx _ mz xz
  have yz' := cl _ my _ mz yz
  have := xy'.symm
  have := xz'.symm
  have := yz'.symm
  have := ix.symm
  have := iy.symm
  have := iz.symm
  simp only [mem_insert,mem_singleton] at mu mv
  grind only
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.only (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mw : w ∈ D) (wi : w ≠ i) (wj : w ≠ j) (wk : w ≠ k) : #(fan G S D w) = 0 := by
  by_contra! no
  obtain ⟨x,mx⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  have xo := (mem_sdiff.mp (mem_filter.mp mx).1).2
  have xa : x ≠ a := fun e => xo (e.symm ▸ p.ma)
  have xb : x ≠ b := fun e => xo (e.symm ▸ p.flip.ma)
  have strip : Strip G ({a,b} ∪ {x}) 3 := by
    by_cases e : G.Adj x a
    · exact three (by simp : x ∈ (({a,b} : Finset V) ∪ {x})) (by simp) (by simp)
        xa p.ab.ne xb (fun f => p.ab.ne
          (p.r.unique (mem_filter.mp mx).1 p.ma p.flip.ma e.symm f.symm))
    exact three (by simp : x ∈ (({a,b} : Finset V) ∪ {x})) (by simp) (by simp)
      xb p.ab.ne.symm xa e
  have off {u} (mu : u ∈ P) (wu : w ≠ u) : Off G (fan G S D u) ({a,b} ∪ {x}) := by
    apply (p.clear mu).union
    intro y my z mz
    obtain rfl := mem_singleton.mp mz
    exact p.r.off h (p.inc mu) mw wu.symm _ my _ mx
  have := p.addSize h th mi mj mk ij ik jk (pair (p.two th mi)) strip
    (off mi wi) (off mj wj) (off mk wk)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Book.reduce (p : Book G S D P a b) (h : Bad G) (th : Thick G S)
    (dd : Dense G S) (mi : i ∈ P) (mj : j ∈ P) (mk : k ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    #(S \ D) < #S ∧ Dense G (S \ D) := by
  have only {w} := p.only (w:=w) h th mi mj mk ij ik jk
  have three : P = {i,j,k} := by
    refine Subset.antisymm ?_ (by simp [insert_subset_iff,mi,mj,mk])
    intro x mx
    by_contra m
    simp only [mem_insert,mem_singleton,not_or] at m
    have sz := only (p.inc mx) m.1 m.2.1 m.2.2
    have := p.two th mx
    omega
  have ps : #P = 3 := by simp [three,ij,ik,jk]
  have ds := p.card
  have rem := card_sdiff_of_subset p.r.sub
  have q : 6 ≤ #(S \ D) := by
    have incl {x} : fan G S D x ⊆ S \ D := filter_subset ..
    have sep {x y} (mx : x ∈ P) (my : y ∈ P) (xy : x ≠ y) :
        Disjoint (fan G S D x) (fan G S D y) :=
      (p.r.apart h (p.inc mx) (p.inc my) xy).mono_left fanSub
    have t := card_le_card (show fan G S D i ∪ fan G S D j ∪ fan G S D k ⊆ S \ D from
      union_subset (union_subset incl incl) incl)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep mi mk ik,sep mj mk jk⟩),
      card_union_of_disjoint (sep mi mj ij)] at t
    have := p.two th mi
    have := p.two th mj
    have := p.two th mk
    omega
  have sm : edges G D ≤ 7 := by
    have r := split_edges G p.inc
    have eq : D \ P = {a,b} := by
      ext y
      simp only [p.shape,mem_sdiff,mem_insert,mem_singleton]
      have := p.out
      have := p.flip.out
      grind only
    rw [eq,freeZero p.fr] at r
    have t := cross_bound G P {a,b}
    have e := bound_edges G {a,b}
    simp [pairs,p.ab.ne,ps] at e t
    omega
  have c : (∑ x ∈ D, Six.d G (S \ D) x) ≤ 6 := by
    have za : Six.d G (S \ D) a = 0 := only p.ma (p.both i mi).1.ne (p.both j mj).1.ne (p.both k mk).1.ne
    have zb : Six.d G (S \ D) b = 0 := only p.flip.ma (p.both i mi).2.ne (p.both j mj).2.ne (p.both k mk).2.ne
    have l : ∀ x ∈ P, Six.d G (S \ D) x ≤ 2 := by
      intro x mx
      rw [three] at mx
      simp only [mem_insert,mem_singleton] at mx
      rcases mx with rfl|rfl|rfl
      · exact p.smallFan h th mi mj mk ij ik jk
      · exact p.smallFan h th mj mi mk ij.symm jk ik
      exact p.smallFan h th mk mi mj ik.symm jk.symm ij
    have t : (∑ x ∈ P, Six.d G (S \ D) x) ≤ ∑ _ ∈ P, 2 := sum_le_sum l
    rw [sum_const,smul_eq_mul,ps] at t
    conv_lhs => arg 1; rw [p.shape]
    rw [sum_insert (by simp [p.ab.ne,p.out] : a ∉ insert b P),sum_insert p.flip.out,za,zb]
    omega
  have t := split_edges G p.r.sub
  have := dd.2.1
  exact ⟨by omega,by omega,by omega,fun _ => Or.inl (by omega)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bad.impossible (h : Bad G) (many : 46 ≤ edges G univ) : False := by
  obtain ⟨S,dd,th,mn⟩ := h.core many
  by_cases tf : TriFree G S
  · exact h.tf tf dd th
  unfold TriFree at tf
  push Not at tf
  obtain ⟨u,mu,v,mv,w,mw,uv,uw,vw⟩ := tf
  by_cases one : Single G S
  · exact h.noSingle th one mu mv mw uv uw vw.1
  unfold Single at one
  push Not at one
  obtain ⟨a,ma,b,mb,ab,i,mi,j,mj,ai,bi,aj,bj,ij⟩ := one
  let P := N G S a ∩ N G S b
  let D := insert a (insert b P)
  have pi : i ∈ P := mem_inter.mpr ⟨mem_filter.mpr ⟨mi,ai⟩,mem_filter.mpr ⟨mi,bi⟩⟩
  have pj : j ∈ P := mem_inter.mpr ⟨mem_filter.mpr ⟨mj,aj⟩,mem_filter.mpr ⟨mj,bj⟩⟩
  have p : Book G S D P a b := h.book th ma mb ab (one_lt_card.mpr ⟨i,pi,j,pj,ij⟩)
  by_cases big : 2 < #P
  · obtain ⟨k,mk,n⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,j} : Finset V) < #P by simp [ij];exact big)
    simp only [mem_insert,mem_singleton,not_or] at n
    obtain ⟨lt,d⟩ := p.reduce h th dd pi pj mk ij (Ne.symm n.1) (Ne.symm n.2)
    exact mn _ sdiff_subset lt d
  have cnt := p.r.count h p.ma p.flip.ma (p.inc pi) ab ai bi
    (show fan G S D j ⊆ S \ D from filter_subset ..)
    (p.r.apart h p.ma (p.inc pj) aj.ne) (p.r.apart h p.flip.ma (p.inc pj) bj.ne)
    (p.r.apart h (p.inc pi) (p.inc pj) ij)
  have ds := p.card
  have low : 1 < #P := one_lt_card.mpr ⟨i,pi,j,pj,ij⟩
  have q {x} (m : x ∈ D) := p.r.large4 th m ((degreeLess G m).trans (by omega))
  have := q p.ma
  have := q p.flip.ma
  have := q (p.inc pi)
  have := p.two th pj
  omega

end Erdos556.Pentagon
end
namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a


def Chord : Prop :=
  ∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a

theorem boolCycle [Fact Chord] (e : Edge) (s : ∀ i j, e i j = e j i) : Win e :=
  (Fact.out : Chord) e s
end Erdos556.FiveDisjoint

section
variable [chordFact : Fact Erdos556.FiveDisjoint.Chord]
include chordFact

-- FiveSide
section
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev I := FiveDisjoint.I
abbrev Edge := FiveDisjoint.Edge
abbrev valid := FiveDisjoint.valid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧ e a b = e c d ∧
      e a b = e d f ∧ e a b = e f a :=
  FiveDisjoint.boolCycle e s

end Erdos556.Five
end

-- FiveFinish
section
namespace Erdos556.FiveFinish

open FiveDisjoint
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lift {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r)
    (a b u v w : I) (ok : valid a b u v w)
    (bu : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f b) (f u)))
    (uv : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f u) (f v)))
    (vw : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f v) (f w)))
    (wa : Five.bit r (c.color (f a) (f b)) = Five.bit r (c.color (f w) (f a))) :
    HasMonoCycle c 5 := by
  obtain ⟨nd,p,q,s,t,z⟩ := ok
  have sep := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
  let g : Fin 5 → I := [a,b,u,v,w].get
  have gi : ∀ i j, g i = g j → i = j := by
    intro i j h
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (sep _ _ i.isLt j.isLt lt h)
    · exact Fin.ext eq
    · exact False.elim (sep _ _ j.isLt i.isLt gt h.symm)
  have na := avoid a b (sep 0 1 (by simp) (by simp) (by decide)) p
  have nb := avoid b u (sep 1 2 (by simp) (by simp) (by decide)) q
  have nu := avoid u v (sep 2 3 (by simp) (by simp) (by decide)) s
  have nv := avoid v w (sep 3 4 (by simp) (by simp) (by decide)) t
  have nw := avoid w a (Ne.symm (sep 0 4 (by simp) (by simp) (by decide))) z
  refine ⟨fun i => f (g i), c.color (f a) (f b), fun i j h => gi i j (inj _ _ h), ?_⟩
  intro i
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (Five.bit_inj r _ _ na nb bu).symm
  · exact (Five.bit_inj r _ _ na nu uv).symm
  · exact (Five.bit_inj r _ _ na nv vw).symm
  · exact (Five.bit_inj r _ _ na nw wa).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ring {m : Nat} (c : Coloring m) (r : Color) (f : I → Vertex m)
    (inj : ∀ x y, f x = f y → x = y)
    (avoid : ∀ x y, x ≠ y → legalPair x y → c.color (f x) (f y) ≠ r) :
    HasMonoCycle c 5 := by
  let e : Edge := fun i j => Five.bit r (c.color (f i) (f j))
  have sym : ∀ i j, e i j = e j i :=
    fun i j => congrArg (Five.bit r) (c.symm (f i) (f j))
  obtain ⟨a,b,u,v,w,ok,bu,uv,vw,wa⟩ := boolCycle e sym
  exact lift c r f inj avoid a b u v w ok bu uv vw wa

end Erdos556.FiveFinish
end

namespace Erdos556.Pentagon
open Finset SimpleGraph Levels
private theorem allEdges {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Levels.edges G univ = #G.edgeFinset := by
  have eq : (∑ x, Six.d G univ x) = ∑ x, G.degree x := by
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    unfold Six.d Six.N
    congr 1
    ext y
    simp
  rw [Levels.hand, sum_degrees_eq_twice_card_edges] at eq
  omega

theorem ramsey5 : RamseyCycle 5 17 := by
  intro c
  by_contra avoid
  obtain ⟨r,hr⟩ := exists_colour_above (B:=45) c (by decide)
  let G := c.colourGraph r
  have h : Bad G := by
    constructor
    · intro a b d e g ab bd de eg ga nd
      let f : Fin 5 → Vertex 17 := [a,b,d,e,g].get
      apply avoid
      refine ⟨f,r,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
      simp only [Fin.forall_fin_succ]
      exact ⟨ab.2,bd.2,de.2,eg.2,ga.2,fun i => Fin.elim0 i⟩
    intro A n strip
    obtain ⟨l,nd,len,_,no⟩ := strip
    by_contra! big
    let pos : Fin 9 → Fin l.length := fun i => ⟨i.val,by omega⟩
    let f : Fin 9 → Vertex 17 := fun i => l.get (pos i)
    have fi : ∀ i j, f i = f j → i = j :=
      by
        intro i j e
        have u : pos i = pos j := nd.get_inj_iff.mp e
        exact Fin.ext (show (pos i).val = (pos j).val from congrArg Fin.val u)
    apply avoid
    apply FiveFinish.ring c r f fi
    intro i j ne ok eq
    have e : G.Adj (f i) (f j) := ⟨fun q => ne (fi i j q),eq⟩
    unfold FiveDisjoint.legalPair at ok
    have diff : i.val ≠ j.val := fun q => ne (Fin.ext q)
    rcases show i.val+1 < j.val ∨ j.val+1 < i.val by omega with lt | gt
    · exact no i.val j.val (pos i).isLt (pos j).isLt lt e
    exact no j.val i.val (pos j).isLt (pos i).isLt gt e.symm
  apply h.impossible
  rw [allEdges]
  exact hr
end Erdos556.Pentagon
end

theorem result : (∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a) →
  ∀ c : Fin 17 → Fin 17 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 5 → Fin 17) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k := by
  intro chord c sy
  letI : Fact Erdos556.FiveDisjoint.Chord := ⟨chord⟩
  obtain ⟨f,k,hf,e⟩ := Erdos556.Pentagon.ramsey5 ⟨c,sy⟩
  exact ⟨f,k,fun {_ _} h => hf _ _ h,e⟩

end Pentagon

namespace MissingColour

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- CoreMax
section
namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
end
namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a


theorem boolCycle [Fact ChordCycle] (e : Edge) (s : ∀ i j, e i j = e j i) : Win e :=
  (Fact.out : ChordCycle) e s
end Erdos556.FiveDisjoint
section
variable [chordFact : Fact ChordCycle]
include chordFact

-- FiveSide
section
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev I := FiveDisjoint.I
abbrev Edge := FiveDisjoint.Edge
abbrev valid := FiveDisjoint.valid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧ e a b = e c d ∧
      e a b = e d f ∧ e a b = e f a :=
  FiveDisjoint.boolCycle e s

end Erdos556.Five
end

-- Seven
section
namespace Erdos556.Seven
abbrev I := Fin 10
abbrev Edge := I → I → Bool

def ordered (e : Edge) (a b : I) := if a.val ≤ b.val then e a b else e b a
def Avoid (e : Edge) : Prop :=
  ∀ (a b c d f g h : I) (r : Bool), [a,b,c,d,f,g,h].Nodup →
    ordered e a b = r → ordered e b c = r → ordered e c d = r → ordered e d f = r →
    ordered e f g = r → ordered e g h = r → ordered e h a = r → False
def ban (row : Fin 5 → Bool) (k : Bool) : Prop :=
  ∀ (a b c : Fin 5), [a,b,c].Nodup → row a = k → row b = k → row c = k → False
def row (e : Edge) (x : I) (a : Fin 5) := e (Fin.castAdd 5 a) x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem splitEdge (b k : Bool) (yes : b = k → False)
    (no : b = (!k) → False) : False := by
  cases b <;> cases k <;> first | exact yes rfl | exact no rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_pos (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (r7 : ban (row e 7) k)
    (r8 : ban (row e 8) k)
    (r9 : ban (row e 9) k)
 : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 7 1 2 k (by decide) h5 h4 h25 h28 h15 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 6 2 3 k (by decide) h15 h1 h4 h32 h21 h18 h28)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 8 1 2 3 4 k (by decide) h6 h8 h16 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 7) k
  (fun h22 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h22 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h7 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h26 h29 h23 h22 h7 h6 h36)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))))
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 1 2 3 4 0 6 k (by decide) h16 h10 h18 h25 h4 h6 h41)
  (fun h41 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => avoid 6 1 5 3 7 0 8 (!k) (by decide) h14 h13 h26 h28 h7 h8 h41))
  (fun h27 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h13 h14 h27 h28 h7 h8 h38)))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h26 h28 h22 h23 h8 h6 h36)))
  (fun h13 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h13 h14 h6 h8 h29 h28 h37))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))))
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 1 2 3 4 0 8 k (by decide) h15 h10 h18 h25 h4 h8 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h26 => avoid 7 3 5 2 6 1 8 (!k) (by decide) h28 h26 h20 h21 h14 h16 h43)))
  (fun h8 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h20 h21 h14 h16 h8 h7 h37))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 0 9 1 2 3 4 k (by decide) h6 h9 h17 h10 h18 h25 h32)
  (fun h9 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => avoid 6 1 5 3 9 0 7 (!k) (by decide) h14 h13 h26 h30 h9 h7 h40))
  (fun h27 => avoid 5 1 6 3 9 0 7 (!k) (by decide) h13 h14 h27 h30 h9 h7 h37))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h33 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h31 h33 h28 h29 h16 h14 h36)))
  (fun h7 => avoid 5 3 7 0 6 1 8 (!k) (by decide) h26 h28 h7 h6 h14 h16 h38)))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40)))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h17 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 8 2 k (by decide) h15 h1 h4 h25 h29 h23 h22)
  (fun h22 => avoid 5 4 7 2 6 1 8 (!k) (by decide) h31 h33 h22 h21 h14 h16 h38)))
  (fun h23 => avoid 6 2 8 1 5 4 7 (!k) (by decide) h21 h23 h16 h13 h31 h33 h40))
  (fun h29 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h31 h33 h28 h29 h16 h14 h36)))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 2 3 4 0 1 5 k (by decide) h23 h18 h25 h4 h1 h13 h38)
  (fun h38 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => avoid 5 6 7 3 8 1 9 (!k) (by decide) h36 h40 h28 h29 h16 h17 h39))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40))))
  (fun h21 => avoid 5 3 7 2 6 1 8 (!k) (by decide) h26 h28 h22 h21 h14 h16 h38))
  (fun h7 => avoid 5 3 7 0 6 1 8 (!k) (by decide) h26 h28 h7 h6 h14 h16 h38)))
  (fun h24 => avoid 5 3 7 2 9 1 6 (!k) (by decide) h26 h28 h22 h24 h17 h14 h36))
  (fun h23 => avoid 5 3 7 2 8 1 6 (!k) (by decide) h26 h28 h22 h23 h16 h14 h36))))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h42 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h29 => avoid 5 6 9 1 8 3 7 (!k) (by decide) h36 h42 h17 h16 h29 h28 h37)))
  (fun h9 => avoid 5 3 7 0 9 1 6 (!k) (by decide) h26 h28 h7 h9 h17 h14 h36))
  (fun h8 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36)))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))))))
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31))))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h26 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h16 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 4 5) k
  (fun h31 => avoid 9 3 2 1 0 5 4 k (by decide) h30 h18 h10 h1 h5 h31 h35)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 9 3 2 1 0 6 4 k (by decide) h30 h18 h10 h1 h6 h32 h35)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 5 1 2 3 4 k (by decide) h9 h5 h13 h10 h18 h25 h35)
  (fun h9 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => avoid 5 6 7 1 8 0 9 (!k) (by decide) h36 h40 h15 h16 h8 h9 h39)))
  (fun h34 => avoid 5 4 8 1 6 0 9 (!k) (by decide) h31 h34 h16 h14 h6 h9 h39))
  (fun h28 => avoid 5 3 7 1 6 0 9 (!k) (by decide) h26 h28 h15 h14 h6 h9 h39)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h34 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h33 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 3 4 0 1 2 5 k (by decide) h28 h25 h4 h1 h10 h20 h37)
  (fun h37 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 0 1 2 3 4 8 k (by decide) h9 h1 h10 h18 h25 h34 h45)
  (fun h45 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h27 => avoid 8 1 6 3 5 4 9 (!k) (by decide) h16 h14 h27 h26 h31 h35 h45)))
  (fun h34 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h9 => avoid 5 4 9 0 6 1 7 (!k) (by decide) h31 h35 h9 h6 h14 h15 h37)))
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h28 => avoid 6 1 7 3 5 4 9 (!k) (by decide) h14 h15 h28 h26 h31 h35 h42)))))
  (fun h30 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 3 4 0 1 2 9 k (by decide) h27 h25 h4 h1 h10 h24 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 3 4 0 1 2 5 k (by decide) h29 h25 h4 h1 h10 h20 h38)
  (fun h38 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h21 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h13 => avoid 6 2 8 1 5 3 9 (!k) (by decide) h21 h23 h16 h13 h26 h30 h42))
  (fun h17 => avoid 5 3 9 1 8 2 6 (!k) (by decide) h26 h30 h17 h16 h23 h21 h36)))
  (fun h28 => avoid 5 6 9 3 7 1 8 (!k) (by decide) h36 h42 h30 h28 h15 h16 h38)))
  (fun h20 => avoid 6 1 8 2 5 3 9 (!k) (by decide) h14 h16 h23 h20 h26 h30 h42))
  (fun h33 => avoid 6 1 7 4 5 3 9 (!k) (by decide) h14 h15 h33 h31 h26 h30 h42)))
  (fun h24 => avoid 5 3 9 2 8 1 6 (!k) (by decide) h26 h30 h24 h23 h16 h14 h36))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 4 0 1 2 3 8 k (by decide) h31 h4 h1 h10 h18 h29 h38)
  (fun h38 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39))
  (fun h33 => avoid 5 3 6 1 7 4 8 (!k) (by decide) h26 h27 h14 h15 h33 h34 h38)))
  (fun h31 => avoid 5 4 8 1 6 3 9 (!k) (by decide) h31 h34 h16 h14 h27 h30 h39)))
  (fun h35 => avoid 5 1 8 4 9 3 6 (!k) (by decide) h13 h16 h34 h35 h30 h27 h36))))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h17 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 2 1 0 4 6 3 k (by decide) h24 h10 h1 h4 h32 h27 h30)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h21 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h13 => avoid 6 2 9 1 5 3 8 (!k) (by decide) h21 h24 h17 h13 h26 h29 h41))
  (fun h16 => avoid 5 3 8 1 9 2 6 (!k) (by decide) h26 h29 h16 h17 h24 h21 h36)))
  (fun h28 => avoid 5 6 8 3 7 1 9 (!k) (by decide) h36 h41 h29 h28 h15 h17 h39)))
  (fun h20 => avoid 6 1 9 2 5 3 8 (!k) (by decide) h14 h17 h24 h20 h26 h29 h41))
  (fun h33 => avoid 6 1 7 4 5 3 8 (!k) (by decide) h14 h15 h33 h31 h26 h29 h41)))
  (fun h23 => avoid 5 3 8 2 9 1 6 (!k) (by decide) h26 h29 h23 h24 h17 h14 h36))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 3 2 1 0 6 4 k (by decide) h30 h18 h10 h1 h6 h32 h35)
  (fun h35 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h10 h18 h25 h34 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => avoid 5 6 8 3 7 1 9 (!k) (by decide) h36 h41 h29 h28 h15 h17 h39)))
  (fun h33 => avoid 5 3 6 1 7 4 9 (!k) (by decide) h26 h27 h14 h15 h33 h35 h39)))
  (fun h31 => avoid 5 4 9 1 6 3 8 (!k) (by decide) h31 h35 h17 h14 h27 h29 h38)))
  (fun h34 => avoid 5 3 8 4 9 1 6 (!k) (by decide) h26 h29 h34 h35 h17 h14 h36)))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h30 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 9 1 2 3 4 k (by decide) h5 h9 h17 h10 h18 h25 h31)
  (fun h17 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38)))
  (fun h9 => avoid 5 1 6 3 9 0 8 (!k) (by decide) h13 h14 h27 h30 h9 h8 h38))
  (fun h7 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h13 h15 h7 h8 h29 h27 h36))))
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h33 => avoid 5 1 7 4 9 3 6 (!k) (by decide) h13 h15 h33 h35 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h28 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 1 0 5 2 3 4 k (by decide) h17 h1 h5 h20 h18 h25 h35)
  (fun h35 => avoid 5 1 7 4 9 3 6 (!k) (by decide) h13 h15 h33 h35 h30 h27 h36)))
  (fun h40 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h17 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38))
  (fun h34 => avoid 5 1 8 4 9 3 6 (!k) (by decide) h13 h16 h34 h35 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 1 8 3 9 (!k) (by decide) h36 h40 h15 h16 h29 h30 h39)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h10 h18 h25 h32 h41)
  (fun h41 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39)))
  (fun h9 => avoid 5 1 7 0 9 3 6 (!k) (by decide) h13 h15 h7 h9 h30 h27 h36))
  (fun h8 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h13 h15 h7 h8 h29 h27 h36))))))
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h31 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))))))))
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h36 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 5) k
  (fun h26 => avoid 8 2 1 0 5 3 4 k (by decide) h23 h10 h1 h5 h26 h25 h34)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h15 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h22 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h32 h31 h13 h15 h22 h23 h41)))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h7 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h16 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h32 h31 h13 h16 h8 h7 h40)))
  (fun h20 => avoid 6 4 5 2 8 0 7 (!k) (by decide) h32 h31 h20 h23 h8 h7 h40))
  (fun h21 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h31 h32 h21 h23 h8 h7 h37)))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h15 => avoid 6 0 7 1 5 2 8 (!k) (by decide) h6 h7 h15 h13 h20 h23 h41))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h26 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => avoid 5 3 6 4 7 1 9 (!k) (by decide) h26 h27 h32 h33 h15 h17 h39)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h22 => avoid 5 3 6 4 7 2 8 (!k) (by decide) h26 h27 h32 h33 h22 h23 h38))))
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h10 h18 h25 h34 h41)
  (fun h41 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 5 2 3 4 k (by decide) h17 h1 h5 h20 h18 h25 h35)
  (fun h17 => avoid 6 4 5 1 9 0 8 (!k) (by decide) h32 h31 h13 h17 h9 h8 h41)))
  (fun h20 => avoid 6 4 5 2 9 0 8 (!k) (by decide) h32 h31 h20 h24 h9 h8 h41))
  (fun h21 => avoid 5 4 6 2 9 0 8 (!k) (by decide) h31 h32 h21 h24 h9 h8 h38))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h33 h31 h20 h23 h41)))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41))))
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h35 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h16 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h13 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => avoid 5 6 7 4 9 1 8 (!k) (by decide) h36 h40 h33 h35 h17 h16 h38)))
  (fun h24 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36))
  (fun h22 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h13 h16 h23 h22 h33 h32 h36)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => avoid 5 0 4 8 1 2 3 k (by decide) h5 h4 h34 h16 h10 h18 h26)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 3 2 1 0 8 4 k (by decide) h26 h18 h10 h1 h8 h34 h31)
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h8 => avoid 5 1 8 0 6 4 7 (!k) (by decide) h13 h16 h8 h6 h32 h33 h37))))
  (fun h15 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h20 h23 h16 h15 h33 h32 h36))
  (fun h22 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h13 h16 h23 h22 h33 h32 h36)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h42 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 7 2 3 4 k (by decide) h16 h1 h7 h22 h18 h25 h34)
  (fun h16 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h31 h33 h15 h16 h23 h21 h36)))
  (fun h22 => avoid 5 6 9 4 7 2 8 (!k) (by decide) h36 h42 h35 h33 h22 h23 h38)))
  (fun h9 => avoid 5 2 8 0 9 4 6 (!k) (by decide) h20 h23 h8 h9 h35 h32 h36))
  (fun h7 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h31 h33 h7 h8 h23 h21 h36))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))))))
  (fun h34 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h20 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h26 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h33 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 9 1 0 4 3 7 2 k (by decide) h17 h1 h4 h25 h28 h22 h24)
  (fun h28 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 4 9 1 2 3 k (by decide) h5 h4 h35 h17 h10 h18 h26)
  (fun h35 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 9 1 0 4 3 8 2 k (by decide) h17 h1 h4 h25 h29 h23 h24)
  (fun h23 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 3 6) k
  (fun h27 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h27 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h20 h23 h34 h33 h28 h27 h36))
  (fun h7 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h20 h23 h34 h33 h7 h6 h36)))
  (fun h29 => avoid 5 6 7 3 8 4 9 (!k) (by decide) h36 h40 h28 h29 h34 h35 h39)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))))))
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h15 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h16 => avoid 5 6 7 4 8 1 9 (!k) (by decide) h36 h40 h33 h34 h16 h17 h39)))
  (fun h13 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 2 3 4 0 1 8 k (by decide) h24 h18 h25 h4 h1 h16 h45)
  (fun h45 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => avoid 5 1 9 4 7 0 6 (!k) (by decide) h13 h17 h35 h33 h7 h6 h36))))
  (fun h15 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39))
  (fun h21 => avoid 8 4 6 2 5 1 9 (!k) (by decide) h34 h32 h21 h20 h13 h17 h45)))
  (fun h16 => avoid 5 6 7 4 8 1 9 (!k) (by decide) h36 h40 h33 h34 h16 h17 h39)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h23 => avoid 6 4 8 2 5 1 9 (!k) (by decide) h32 h34 h23 h20 h13 h17 h42)))))
  (fun h24 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 1 0 4 3 7 2 k (by decide) h14 h1 h4 h25 h28 h22 h21)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 3 4 0 1 2 6 k (by decide) h30 h25 h4 h1 h10 h21 h42)
  (fun h42 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => r9 0 3 4 (by decide) h9 h30 h35)
  (fun h35 => avoid 5 2 9 4 7 0 6 (!k) (by decide) h20 h24 h35 h33 h7 h6 h36)))
  (fun h9 => avoid 5 2 9 0 6 4 7 (!k) (by decide) h20 h24 h9 h6 h32 h33 h37))))
  (fun h15 => avoid 6 4 7 1 5 2 9 (!k) (by decide) h32 h33 h15 h13 h20 h24 h42)))
  (fun h30 => avoid 5 2 9 3 7 4 6 (!k) (by decide) h20 h24 h30 h28 h33 h32 h36))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39))
  (fun h16 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h20 h21 h32 h34 h16 h15 h37)))
  (fun h13 => avoid 5 1 7 4 6 2 9 (!k) (by decide) h13 h15 h33 h32 h21 h24 h39)))
  (fun h17 => avoid 5 4 7 1 9 2 6 (!k) (by decide) h31 h33 h15 h17 h24 h21 h36))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 3 5) k
  (fun h26 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h35 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 1 0 4 3 9 2 k (by decide) h14 h1 h4 h25 h30 h24 h21)
  (fun h30 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h15 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 4 7) k
  (fun h33 => r7 0 3 4 (by decide) h7 h28 h33)
  (fun h33 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h13 h15 h33 h34 h8 h6 h36))))
  (fun h7 => avoid 5 2 7 0 6 4 8 (!k) (by decide) h20 h22 h7 h6 h32 h34 h38)))
  (fun h23 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h17 => avoid 6 4 9 1 5 2 7 (!k) (by decide) h32 h35 h17 h13 h20 h22 h40)))
  (fun h16 => avoid 6 4 8 1 5 2 7 (!k) (by decide) h32 h34 h16 h13 h20 h22 h40)))
  (fun h28 => avoid 5 2 7 3 9 4 6 (!k) (by decide) h20 h22 h28 h30 h35 h32 h36))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 3 2 9 1 k (by decide) h6 h4 h25 h18 h24 h17 h14)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 1 2 3 4 0 6 k (by decide) h15 h10 h18 h25 h4 h6 h40)
  (fun h40 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h16 => avoid 5 2 6 4 8 1 9 (!k) (by decide) h20 h21 h32 h34 h16 h17 h39)))
  (fun h13 => avoid 5 1 9 4 6 2 7 (!k) (by decide) h13 h17 h35 h32 h21 h22 h37)))
  (fun h15 => avoid 5 2 7 1 9 4 6 (!k) (by decide) h20 h22 h15 h17 h35 h32 h36)))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 7 1 2 3 k (by decide) h5 h4 h33 h15 h10 h18 h26)
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 4 9 1 2 3 k (by decide) h5 h4 h35 h17 h10 h18 h26)
  (fun h35 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38)))
  (fun h17 => avoid 5 4 6 2 9 1 7 (!k) (by decide) h31 h32 h21 h24 h17 h15 h37))
  (fun h16 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h20 h22 h15 h16 h34 h32 h36)))))
  (fun h33 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 5 1 2 k (by decide) h8 h4 h25 h26 h13 h10 h23)
  (fun h8 => avoid 5 4 8 0 9 2 6 (!k) (by decide) h31 h34 h8 h9 h24 h21 h36)))
  (fun h39 => avoid 5 6 8 4 7 2 9 (!k) (by decide) h36 h41 h34 h33 h22 h24 h39)))
  (fun h23 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 5 1 2 3 4 k (by decide) h9 h5 h13 h10 h18 h25 h35)
  (fun h9 => avoid 5 4 7 0 9 2 6 (!k) (by decide) h31 h33 h7 h9 h24 h21 h36)))
  (fun h40 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39)))
  (fun h35 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 1 2 3 4 0 8 k (by decide) h13 h10 h18 h25 h4 h8 h38)
  (fun h38 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38))
  (fun h8 => avoid 5 2 8 0 9 4 6 (!k) (by decide) h20 h23 h8 h9 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 2 8 4 9 (!k) (by decide) h36 h40 h22 h23 h34 h35 h39)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 1 2 3 4 0 8 k (by decide) h14 h10 h18 h25 h4 h8 h41)
  (fun h41 => avoid 5 6 8 2 7 4 9 (!k) (by decide) h36 h41 h23 h22 h33 h35 h39)))
  (fun h9 => avoid 5 2 7 0 9 4 6 (!k) (by decide) h20 h22 h7 h9 h35 h32 h36))
  (fun h8 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h20 h22 h7 h8 h34 h32 h36))))))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h13 => r5 1 2 4 (by decide) h13 h20 h31))))))))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 0 4 3 7 1 2 k (by decide) h6 h4 h25 h28 h15 h10 h21)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h22 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => avoid 5 1 6 4 7 2 8 (!k) (by decide) h13 h14 h32 h33 h22 h23 h38)))
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h23 h29)
  (fun h8 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 5 2 k (by decide) h17 h1 h4 h25 h26 h20 h24)
  (fun h24 => avoid 5 1 6 4 7 2 9 (!k) (by decide) h13 h14 h32 h33 h22 h24 h39)))
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 0 9) k
  (fun h9 => r9 0 2 3 (by decide) h9 h24 h30)
  (fun h9 => avoid 5 4 8 0 9 1 6 (!k) (by decide) h31 h34 h8 h9 h17 h14 h36))
  (fun h30 => avoid 5 4 7 3 9 1 6 (!k) (by decide) h31 h33 h28 h30 h17 h14 h36))
  (fun h24 => avoid 5 4 7 2 9 1 6 (!k) (by decide) h31 h33 h22 h24 h17 h14 h36)))))
  (fun h26 => avoid 6 1 5 3 7 4 8 (!k) (by decide) h14 h13 h26 h28 h33 h34 h41)))
  (fun h20 => avoid 6 1 5 2 7 4 8 (!k) (by decide) h14 h13 h20 h22 h33 h34 h41)))
  (fun h29 => avoid 5 1 6 4 8 3 7 (!k) (by decide) h13 h14 h32 h34 h29 h28 h37))
  (fun h23 => avoid 5 1 6 4 8 2 7 (!k) (by decide) h13 h14 h32 h34 h23 h22 h37))))))))
  (fun h15 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h22 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h26 h29 h23 h22 h15 h14 h36))
  (fun h33 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h26 h29 h16 h15 h33 h32 h36))))
  (fun h31 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h13 => splitEdge (e 0 7) k
  (fun h7 => r7 0 2 3 (by decide) h7 h22 h28)
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 2 1 0 5 3 4 k (by decide) h24 h10 h1 h5 h26 h25 h35)
  (fun h24 => avoid 5 4 6 1 8 2 9 (!k) (by decide) h31 h32 h14 h16 h23 h24 h39)))
  (fun h35 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => r9 0 2 3 (by decide) h9 h24 h30)
  (fun h30 => avoid 5 1 8 3 9 4 6 (!k) (by decide) h13 h16 h29 h30 h35 h32 h36))
  (fun h24 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36))
  (fun h9 => avoid 5 1 7 0 9 4 6 (!k) (by decide) h13 h15 h7 h9 h35 h32 h36)))))
  (fun h26 => avoid 6 4 5 3 8 1 7 (!k) (by decide) h32 h31 h26 h29 h16 h15 h40)))
  (fun h20 => avoid 6 4 5 2 8 1 7 (!k) (by decide) h32 h31 h20 h23 h16 h15 h40)))
  (fun h28 => avoid 5 4 6 1 7 3 8 (!k) (by decide) h31 h32 h14 h15 h28 h29 h38))
  (fun h22 => avoid 5 4 6 1 7 2 8 (!k) (by decide) h31 h32 h14 h15 h22 h23 h38)))))))
  (fun h34 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 9 1 2 3 k (by decide) h6 h4 h35 h17 h10 h18 h27)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 2 1 0 4 9 3 k (by decide) h21 h10 h1 h4 h35 h30 h27)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 3 4 0 1 2 6 k (by decide) h29 h25 h4 h1 h10 h21 h41)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 4 0 1 2 3 8 k (by decide) h35 h4 h1 h10 h18 h29 h45)
  (fun h45 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 3 4 0 1 2 6 k (by decide) h26 h25 h4 h1 h10 h21 h36)
  (fun h36 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h28 => avoid 5 4 6 1 9 3 7 (!k) (by decide) h31 h32 h14 h17 h30 h28 h37))))
  (fun h33 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39)))
  (fun h26 => avoid 8 4 6 1 5 3 9 (!k) (by decide) h34 h32 h14 h13 h26 h30 h45))))
  (fun h29 => avoid 5 1 6 4 8 3 9 (!k) (by decide) h13 h14 h32 h34 h29 h30 h39)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38)))
  (fun h30 => avoid 5 1 6 4 9 3 8 (!k) (by decide) h13 h14 h32 h35 h30 h29 h38))
  (fun h28 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h13 h15 h28 h29 h34 h32 h36))))
  (fun h16 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h22 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h33 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 5 2 k (by decide) h17 h1 h4 h25 h26 h20 h24)
  (fun h24 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36)))
  (fun h40 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h17 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))
  (fun h23 => avoid 5 1 8 2 9 4 6 (!k) (by decide) h13 h16 h23 h24 h35 h32 h36)))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))
  (fun h24 => avoid 5 1 7 2 9 4 6 (!k) (by decide) h13 h15 h22 h24 h35 h32 h36))
  (fun h23 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h13 h15 h22 h23 h34 h32 h36))))))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))))))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 1 0 7 2 3 4 k (by decide) h13 h1 h7 h22 h18 h25 h31)
  (fun h22 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => avoid 5 0 6 3 7 1 8 (!k) (by decide) h5 h6 h27 h28 h15 h16 h38)))
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h29 => splitEdge (e 4 8) k
  (fun h34 => r8 1 2 4 (by decide) h16 h23 h34)
  (fun h34 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h17 => avoid 5 0 6 3 7 1 9 (!k) (by decide) h5 h6 h27 h28 h15 h17 h39)))
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 4 9) k
  (fun h35 => r9 1 2 4 (by decide) h17 h24 h35)
  (fun h35 => avoid 5 3 8 4 9 0 6 (!k) (by decide) h26 h29 h34 h35 h9 h6 h36))
  (fun h24 => avoid 5 3 7 2 9 0 6 (!k) (by decide) h26 h28 h22 h24 h9 h6 h36))
  (fun h17 => avoid 5 3 7 1 9 0 6 (!k) (by decide) h26 h28 h15 h17 h9 h6 h36)))))
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h26 h28 h22 h23 h8 h6 h36))
  (fun h16 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h26 h28 h15 h16 h8 h6 h36))))))
  (fun h7 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 3 4 0 1 2 5 k (by decide) h29 h25 h4 h1 h10 h20 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 5 2 3 k (by decide) h16 h1 h4 h31 h20 h18 h29)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h33 => r7 1 2 4 (by decide) h15 h22 h33)
  (fun h33 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 4 5 2 3 k (by decide) h17 h1 h4 h31 h20 h18 h30)
  (fun h17 => avoid 5 3 6 0 8 1 9 (!k) (by decide) h26 h27 h6 h8 h16 h17 h39)))
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => r9 1 2 4 (by decide) h17 h24 h35)
  (fun h24 => avoid 5 0 8 2 9 3 6 (!k) (by decide) h5 h8 h23 h24 h30 h27 h36))
  (fun h17 => avoid 5 0 8 1 9 3 6 (!k) (by decide) h5 h8 h16 h17 h30 h27 h36))
  (fun h35 => avoid 5 0 7 4 9 3 6 (!k) (by decide) h5 h7 h33 h35 h30 h27 h36))))
  (fun h15 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h26 h28 h15 h16 h8 h6 h36))))
  (fun h22 => avoid 5 3 6 0 7 2 8 (!k) (by decide) h26 h27 h6 h7 h22 h23 h38)))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 1 0 4 3 9 2 k (by decide) h13 h1 h4 h25 h30 h24 h20)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => avoid 5 6 8 3 7 0 9 (!k) (by decide) h36 h41 h29 h28 h7 h9 h39)))
  (fun h22 => avoid 5 3 6 0 7 2 9 (!k) (by decide) h26 h27 h6 h7 h22 h24 h39))
  (fun h23 => avoid 5 3 8 2 9 0 6 (!k) (by decide) h26 h29 h23 h24 h9 h6 h36)))))
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38)))
  (fun h17 => avoid 5 0 6 3 9 1 8 (!k) (by decide) h5 h6 h27 h30 h17 h16 h38))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36))))
  (fun h8 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 1 0 4 5 2 3 k (by decide) h15 h1 h4 h31 h20 h18 h28)
  (fun h15 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h28 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h17 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36)))
  (fun h40 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h9 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 2 3 4 0 1 8 k (by decide) h20 h18 h25 h4 h1 h16 h38)
  (fun h38 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))
  (fun h16 => avoid 5 0 8 1 9 3 6 (!k) (by decide) h5 h8 h16 h17 h30 h27 h36)))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 2 3 4 0 1 8 k (by decide) h21 h18 h25 h4 h1 h16 h41)
  (fun h41 => avoid 5 6 8 0 7 3 9 (!k) (by decide) h36 h41 h8 h7 h28 h30 h39)))
  (fun h17 => avoid 5 0 7 1 9 3 6 (!k) (by decide) h5 h7 h15 h17 h30 h27 h36))
  (fun h16 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36)))))))))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 2 3 4 0 1 5 k (by decide) h23 h18 h25 h4 h1 h13 h38)
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h29 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h26 h29 h34 h33 h7 h6 h36)))
  (fun h20 => avoid 5 2 6 0 8 4 7 (!k) (by decide) h20 h21 h6 h8 h34 h33 h37)))))
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 3 4 0 1 2 8 k (by decide) h28 h25 h4 h1 h10 h23 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 4 0 1 2 3 5 k (by decide) h32 h4 h1 h10 h18 h26 h36)
  (fun h36 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 4 0 1 2 3 5 k (by decide) h33 h4 h1 h10 h18 h26 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => r7 1 3 4 (by decide) h15 h28 h33)
  (fun h15 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 2 1 0 4 5 3 k (by decide) h24 h10 h1 h4 h31 h26 h30)
  (fun h30 => avoid 5 2 6 0 8 3 9 (!k) (by decide) h20 h21 h6 h8 h29 h30 h39)))
  (fun h24 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => r9 1 3 4 (by decide) h17 h30 h35)
  (fun h35 => avoid 5 0 8 4 9 2 6 (!k) (by decide) h5 h8 h34 h35 h24 h21 h36))
  (fun h30 => avoid 5 0 8 3 9 2 6 (!k) (by decide) h5 h8 h29 h30 h24 h21 h36))
  (fun h17 => avoid 5 0 7 1 9 2 6 (!k) (by decide) h5 h7 h15 h17 h24 h21 h36))))))
  (fun h31 => avoid 5 4 8 0 6 2 7 (!k) (by decide) h31 h34 h8 h6 h21 h22 h37))))
  (fun h26 => avoid 7 2 6 0 5 3 8 (!k) (by decide) h22 h21 h6 h5 h26 h29 h43)))
  (fun h33 => avoid 5 0 6 2 7 4 8 (!k) (by decide) h5 h6 h21 h22 h33 h34 h38))
  (fun h28 => avoid 5 0 6 2 7 3 8 (!k) (by decide) h5 h6 h21 h22 h28 h29 h38)))))))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 2 3 4 0 1 5 k (by decide) h22 h18 h25 h4 h1 h13 h37)
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 7 8) k
  (fun h43 => avoid 8 3 4 0 1 2 7 k (by decide) h29 h25 h4 h1 h10 h22 h43)
  (fun h43 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 4 0 1 2 3 5 k (by decide) h32 h4 h1 h10 h18 h26 h36)
  (fun h36 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 4 0 1 2 3 5 k (by decide) h34 h4 h1 h10 h18 h26 h38)
  (fun h38 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => r8 1 3 4 (by decide) h16 h29 h34)
  (fun h16 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 2 1 0 4 5 3 k (by decide) h24 h10 h1 h4 h31 h26 h30)
  (fun h30 => avoid 5 2 6 0 7 3 9 (!k) (by decide) h20 h21 h6 h7 h28 h30 h39)))
  (fun h24 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => r9 1 3 4 (by decide) h17 h30 h35)
  (fun h17 => avoid 5 0 8 1 9 2 6 (!k) (by decide) h5 h8 h16 h17 h24 h21 h36))
  (fun h35 => avoid 5 0 7 4 9 2 6 (!k) (by decide) h5 h7 h33 h35 h24 h21 h36))
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36))))))
  (fun h31 => avoid 5 4 7 0 6 2 8 (!k) (by decide) h31 h33 h7 h6 h21 h23 h38))))
  (fun h26 => avoid 7 3 5 0 6 2 8 (!k) (by decide) h28 h26 h5 h6 h21 h23 h43)))
  (fun h29 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h21 h23 h29 h28 h37)))
  (fun h34 => avoid 5 0 6 2 8 4 7 (!k) (by decide) h5 h6 h21 h23 h34 h33 h37)))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => avoid 5 6 8 2 7 0 9 (!k) (by decide) h36 h41 h23 h22 h7 h9 h39))
  (fun h31 => avoid 6 2 7 0 5 4 9 (!k) (by decide) h21 h22 h7 h5 h31 h35 h42))))
  (fun h34 => avoid 5 0 6 2 8 4 9 (!k) (by decide) h5 h6 h21 h23 h34 h35 h39))
  (fun h33 => avoid 5 0 6 2 7 4 9 (!k) (by decide) h5 h6 h21 h22 h33 h35 h39))))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h10 h18 h25 h31 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => avoid 5 6 7 2 8 0 9 (!k) (by decide) h36 h40 h22 h23 h8 h9 h39))))
  (fun h30 => avoid 5 0 6 2 9 3 7 (!k) (by decide) h5 h6 h21 h24 h30 h28 h37))
  (fun h29 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h21 h23 h29 h28 h37)))))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))
  (fun h30 => avoid 5 0 6 2 9 3 8 (!k) (by decide) h5 h6 h21 h24 h30 h29 h38))
  (fun h28 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h28 h29 h23 h21 h36))))
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36)))
  (fun h40 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39)))
  (fun h9 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 4 0 1 2 3 8 k (by decide) h31 h4 h1 h10 h18 h29 h38)
  (fun h38 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38))
  (fun h29 => avoid 5 0 8 3 9 2 6 (!k) (by decide) h5 h8 h29 h30 h24 h21 h36)))
  (fun h39 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39)))
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => avoid 5 6 8 0 7 2 9 (!k) (by decide) h36 h41 h8 h7 h22 h24 h39)))
  (fun h30 => avoid 5 0 7 3 9 2 6 (!k) (by decide) h5 h7 h28 h30 h24 h21 h36))
  (fun h29 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h28 h29 h23 h21 h36)))))))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))))
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))))
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_high (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (r7 : ban (row e 7) (!k))
    (r8 : ban (row e 8) (!k))
    (r9 : ban (row e 9) (!k))
 : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))))
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h26 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 1 0 4 6 2 3 k (by decide) h15 h1 h4 h32 h21 h18 h28)
  (fun h28 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h17 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 2 1 0 9 3 4 k (by decide) h21 h10 h1 h9 h30 h25 h32)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 9 1 5 3 7 (!k) (by decide) h6 h9 h17 h13 h26 h28 h40))))
  (fun h7 => avoid 5 3 7 0 9 1 6 (!k) (by decide) h26 h28 h7 h9 h17 h14 h36))))
  (fun h30 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h39 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => avoid 5 6 7 2 8 3 9 (!k) (by decide) h36 h40 h22 h23 h29 h30 h39))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 1 0 5 2 3 4 k (by decide) h15 h1 h5 h20 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 1 0 5 2 3 4 k (by decide) h16 h1 h5 h20 h18 h25 h34)
  (fun h34 => avoid 6 1 5 3 8 4 7 (!k) (by decide) h14 h13 h26 h29 h34 h33 h40)))
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h33 => avoid 5 4 7 3 9 0 6 (!k) (by decide) h31 h33 h28 h30 h9 h6 h36))))
  (fun h8 => avoid 5 6 7 3 9 0 8 (!k) (by decide) h36 h40 h28 h30 h9 h8 h38))
  (fun h7 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))))))
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 1 0 4 6 2 3 k (by decide) h17 h1 h4 h32 h21 h18 h30)
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 1 0 8 2 3 4 k (by decide) h15 h1 h8 h23 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 1 0 8 2 3 4 k (by decide) h17 h1 h8 h23 h18 h25 h35)
  (fun h35 => avoid 5 6 7 4 9 3 8 (!k) (by decide) h36 h40 h33 h35 h30 h29 h38)))
  (fun h34 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h26 h28 h33 h34 h16 h14 h36)))
  (fun h23 => r8 1 2 3 (by decide) h16 h23 h29)))
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 8 1 5 3 7 (!k) (by decide) h6 h8 h16 h13 h26 h28 h40))))
  (fun h7 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36))))
  (fun h17 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => avoid 6 2 1 0 8 3 4 k (by decide) h21 h10 h1 h8 h29 h25 h32)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 7 1 2 3 4 k (by decide) h6 h7 h15 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h27 => avoid 5 3 6 0 8 1 9 (!k) (by decide) h26 h27 h6 h8 h16 h17 h39))))
  (fun h35 => avoid 6 1 9 4 5 3 7 (!k) (by decide) h14 h17 h35 h31 h26 h28 h40))
  (fun h34 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h14 h16 h34 h31 h26 h28 h40)))
  (fun h7 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h26 h28 h7 h8 h16 h14 h36)))
  (fun h29 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => r9 0 1 4 (by decide) h9 h17 h35))
  (fun h31 => avoid 6 1 9 4 5 3 7 (!k) (by decide) h14 h17 h35 h31 h26 h28 h40)))
  (fun h39 => avoid 5 6 7 3 8 1 9 (!k) (by decide) h36 h40 h28 h29 h16 h17 h39))))))))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h15 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 4 0 1 2 3 8 k (by decide) h32 h4 h1 h10 h18 h29 h41)
  (fun h41 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h28 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h27 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 7 4 k (by decide) h29 h18 h10 h1 h7 h33 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 3 2 1 0 5 4 k (by decide) h30 h18 h10 h1 h5 h31 h35)
  (fun h30 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h16 => avoid 5 6 8 1 7 3 9 (!k) (by decide) h36 h41 h16 h15 h28 h30 h39))))
  (fun h31 => avoid 6 3 7 1 5 4 8 (!k) (by decide) h27 h28 h15 h13 h31 h34 h41)))))
  (fun h7 => r7 0 1 3 (by decide) h7 h15 h28))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h27 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h34 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 1 0 4 3 9 2 k (by decide) h16 h1 h4 h25 h30 h24 h23)
  (fun h23 => avoid 6 3 7 1 5 2 8 (!k) (by decide) h27 h28 h15 h13 h20 h23 h41))
  (fun h24 => avoid 6 1 5 2 9 4 8 (!k) (by decide) h14 h13 h20 h24 h35 h34 h41)))
  (fun h7 => avoid 5 6 9 4 8 0 7 (!k) (by decide) h36 h42 h35 h34 h8 h7 h37))))
  (fun h16 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h30 => avoid 5 6 8 4 9 3 7 (!k) (by decide) h36 h41 h34 h35 h30 h28 h37)))))
  (fun h31 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 0 6) k
  (fun h6 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h42 => splitEdge (e 0 7) k
  (fun h7 => avoid 8 3 2 1 0 7 4 k (by decide) h29 h18 h10 h1 h7 h33 h34)
  (fun h7 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h24 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h27 => avoid 5 3 6 1 7 0 8 (!k) (by decide) h26 h27 h14 h15 h7 h8 h38)))
  (fun h21 => avoid 5 4 9 2 6 0 7 (!k) (by decide) h31 h35 h24 h21 h6 h7 h37))))
  (fun h13 => avoid 6 0 7 1 5 4 9 (!k) (by decide) h6 h7 h15 h13 h31 h35 h42))
  (fun h17 => avoid 5 4 9 1 7 0 6 (!k) (by decide) h31 h35 h17 h15 h7 h6 h36))))
  (fun h9 => avoid 5 4 9 0 6 1 7 (!k) (by decide) h31 h35 h9 h6 h14 h15 h37))))
  (fun h34 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 2 3 4 0 1 9 k (by decide) h21 h18 h25 h4 h1 h17 h42)
  (fun h42 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 6 2 3 k (by decide) h16 h1 h4 h32 h21 h18 h29)
  (fun h16 => avoid 5 6 9 4 8 1 7 (!k) (by decide) h36 h42 h35 h34 h16 h15 h37)))
  (fun h21 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => avoid 9 1 0 4 3 8 2 k (by decide) h17 h1 h4 h25 h29 h23 h24)
  (fun h24 => avoid 5 4 9 2 6 1 7 (!k) (by decide) h31 h35 h24 h21 h14 h15 h37))
  (fun h23 => avoid 5 4 8 2 6 1 7 (!k) (by decide) h31 h34 h23 h21 h14 h15 h37)))
  (fun h17 => avoid 5 6 8 4 9 1 7 (!k) (by decide) h36 h41 h34 h35 h17 h15 h37))))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 4 0 1 2 3 9 k (by decide) h32 h4 h1 h10 h18 h30 h42)
  (fun h42 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h28 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h27 => splitEdge (e 4 9) k
  (fun h35 => avoid 9 3 2 1 0 7 4 k (by decide) h30 h18 h10 h1 h7 h33 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h17 => avoid 5 6 9 1 7 3 8 (!k) (by decide) h36 h42 h17 h15 h28 h29 h38)))
  (fun h34 => avoid 5 1 6 3 8 4 9 (!k) (by decide) h13 h14 h27 h29 h34 h35 h39)))
  (fun h31 => avoid 6 3 7 1 5 4 9 (!k) (by decide) h27 h28 h15 h13 h31 h35 h42)))))
  (fun h7 => r7 0 1 3 (by decide) h7 h15 h28))))
  (fun h30 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h21 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 2 1 0 5 3 4 k (by decide) h22 h10 h1 h5 h26 h25 h33)
  (fun h22 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h28 => r7 1 2 3 (by decide) h15 h22 h28))
  (fun h6 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 1 2 3 4 0 6 k (by decide) h16 h10 h18 h25 h4 h6 h41)
  (fun h41 => splitEdge (e 1 5) k
  (fun h13 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 6 0 8 1 2 3 4 k (by decide) h6 h8 h16 h10 h18 h25 h32)
  (fun h8 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 0 9 1 2 3 4 k (by decide) h6 h9 h17 h10 h18 h25 h32)
  (fun h9 => avoid 6 1 5 3 9 0 8 (!k) (by decide) h14 h13 h26 h30 h9 h8 h41)))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h10 h18 h25 h32 h41)
  (fun h41 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => avoid 6 0 7 1 5 3 8 (!k) (by decide) h6 h7 h15 h13 h26 h29 h41)))))
  (fun h8 => avoid 5 3 8 0 6 1 7 (!k) (by decide) h26 h29 h8 h6 h14 h15 h37)))
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h10 h18 h25 h32 h40)
  (fun h7 => avoid 5 3 9 1 7 0 6 (!k) (by decide) h26 h30 h17 h15 h7 h6 h36)))
  (fun h40 => avoid 5 6 7 1 9 3 8 (!k) (by decide) h36 h40 h15 h17 h30 h29 h38))))
  (fun h16 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 6 k (by decide) h9 h1 h10 h18 h25 h32 h42)
  (fun h9 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 0 1 2 3 4 9 k (by decide) h6 h1 h10 h18 h25 h35 h42)
  (fun h35 => r9 0 3 4 (by decide) h9 h30 h35))
  (fun h6 => avoid 5 3 9 0 6 1 7 (!k) (by decide) h26 h30 h9 h6 h14 h15 h37)))
  (fun h42 => avoid 5 6 9 3 8 1 7 (!k) (by decide) h36 h42 h30 h29 h16 h15 h37)))))))
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 6) k
  (fun h27 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 7 3 4 k (by decide) h21 h10 h1 h7 h28 h25 h32)
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h28 => r7 1 3 4 (by decide) h15 h28 h33))
  (fun h22 => r7 1 2 4 (by decide) h15 h22 h33))
  (fun h7 => r7 0 1 4 (by decide) h7 h15 h33))))))
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h36 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h10 h18 h25 h34 h38)
  (fun h38 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => splitEdge (e 2 8) k
  (fun h23 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 4 0 1 2 3 6 k (by decide) h33 h4 h1 h10 h18 h27 h40)
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 7 9) k
  (fun h44 => avoid 9 1 2 3 4 0 7 k (by decide) h17 h10 h18 h25 h4 h7 h44)
  (fun h44 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h15 => splitEdge (e 2 6) k
  (fun h21 => avoid 9 1 0 4 3 6 2 k (by decide) h17 h1 h4 h25 h27 h21 h24)
  (fun h21 => avoid 5 1 7 2 6 0 9 (!k) (by decide) h13 h15 h22 h21 h6 h9 h39)))
  (fun h31 => avoid 7 2 5 4 6 0 9 (!k) (by decide) h22 h20 h31 h32 h6 h9 h44))))
  (fun h17 => avoid 6 0 9 1 5 2 7 (!k) (by decide) h6 h9 h17 h13 h20 h22 h40))))
  (fun h7 => avoid 5 6 9 0 7 2 8 (!k) (by decide) h36 h42 h9 h7 h22 h23 h38))))
  (fun h24 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h39 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 3 2 1 0 5 4 k (by decide) h28 h18 h10 h1 h5 h31 h33)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 3 2 1 0 5 4 k (by decide) h29 h18 h10 h1 h5 h31 h34)
  (fun h29 => avoid 5 6 7 3 8 2 9 (!k) (by decide) h36 h40 h28 h29 h23 h24 h39))))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h8 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h31 h32 h21 h23 h8 h7 h37))))
  (fun h13 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h6 => splitEdge (e 1 7) k
  (fun h15 => avoid 8 0 7 1 2 3 4 k (by decide) h8 h7 h15 h10 h18 h25 h34)
  (fun h15 => avoid 5 1 7 2 9 0 6 (!k) (by decide) h13 h15 h22 h24 h9 h6 h36))))
  (fun h8 => avoid 5 6 7 2 9 0 8 (!k) (by decide) h36 h40 h22 h24 h9 h8 h38))
  (fun h7 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))))))
  (fun h33 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 9) k
  (fun h24 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h24 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 0 4 3 2 6 1 k (by decide) h7 h4 h25 h18 h21 h14 h15)
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 7 1 2 3 4 k (by decide) h8 h7 h15 h10 h18 h25 h34)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => avoid 5 4 6 2 9 0 8 (!k) (by decide) h31 h32 h21 h24 h9 h8 h38))
  (fun h6 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h31 h33 h22 h23 h8 h6 h36)))))
  (fun h15 => r7 1 2 4 (by decide) h15 h22 h33)))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 8) k
  (fun h16 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h21 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h13 h16 h23 h21 h6 h7 h37))
  (fun h22 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h13 h16 h23 h22 h7 h6 h36)))
  (fun h31 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h33 h31 h20 h23 h41))))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41)))
  (fun h8 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h20 h23 h8 h7 h33 h32 h36))))
  (fun h35 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h13 => avoid 8 0 5 1 2 3 4 k (by decide) h8 h5 h13 h10 h18 h25 h34)
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h21 => avoid 5 2 6 0 7 4 9 (!k) (by decide) h20 h21 h6 h7 h33 h35 h39))))
  (fun h17 => avoid 6 4 9 1 5 2 8 (!k) (by decide) h32 h35 h17 h13 h20 h23 h41))
  (fun h15 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h32 h33 h15 h13 h20 h23 h41)))
  (fun h8 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h20 h23 h8 h7 h33 h32 h36)))
  (fun h22 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 9) k
  (fun h9 => avoid 5 1 2 3 4 0 9 k (by decide) h13 h10 h18 h25 h4 h9 h39)
  (fun h9 => r9 0 1 4 (by decide) h9 h17 h35))
  (fun h13 => avoid 6 4 9 1 5 2 8 (!k) (by decide) h32 h35 h17 h13 h20 h23 h41)))
  (fun h39 => avoid 5 6 8 2 7 4 9 (!k) (by decide) h36 h41 h23 h22 h33 h35 h39))))))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 2 3 4 0 1 6 k (by decide) h22 h18 h25 h4 h1 h14 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h39 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 3 7) k
  (fun h28 => avoid 8 1 0 4 3 7 2 k (by decide) h16 h1 h4 h25 h28 h22 h23)
  (fun h28 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 8 1 k (by decide) h9 h4 h25 h18 h23 h16 h17)
  (fun h9 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => avoid 5 6 7 3 8 0 9 (!k) (by decide) h36 h40 h28 h29 h8 h9 h39)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h15 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 0 4 3 2 9 1 k (by decide) h5 h4 h25 h18 h24 h17 h13)
  (fun h24 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h33 => avoid 5 6 7 4 8 2 9 (!k) (by decide) h36 h40 h33 h34 h23 h24 h39))))
  (fun h13 => avoid 6 2 8 4 5 1 7 (!k) (by decide) h21 h23 h34 h31 h13 h15 h40)))))
  (fun h8 => r8 0 2 4 (by decide) h8 h23 h34))))
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 1 7) k
  (fun h15 => avoid 5 0 4 3 2 7 1 k (by decide) h5 h4 h25 h18 h22 h15 h13)
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 0 4 3 2 8 1 k (by decide) h5 h4 h25 h18 h23 h16 h13)
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 9 3 k (by decide) h22 h10 h1 h4 h35 h30 h28)
  (fun h28 => avoid 6 4 8 2 5 3 7 (!k) (by decide) h32 h34 h23 h20 h26 h28 h40))
  (fun h30 => avoid 6 2 5 3 9 1 7 (!k) (by decide) h21 h20 h26 h30 h17 h15 h40))))
  (fun h8 => avoid 5 6 9 1 7 0 8 (!k) (by decide) h36 h42 h17 h15 h7 h8 h38)))
  (fun h33 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h24 => avoid 5 6 7 1 9 2 8 (!k) (by decide) h36 h40 h15 h17 h24 h23 h38)))
  (fun h35 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))))
  (fun h13 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h6 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h42 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 7 1 k (by decide) h8 h4 h25 h18 h22 h15 h16)
  (fun h8 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 5 0 7 1 2 3 4 k (by decide) h5 h7 h15 h10 h18 h25 h31)
  (fun h7 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 9 4 k (by decide) h26 h18 h10 h1 h9 h35 h31)
  (fun h26 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h27 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h26 h27 h32 h34 h8 h7 h37))))
  (fun h31 => avoid 6 0 8 4 5 1 9 (!k) (by decide) h6 h8 h34 h31 h13 h17 h42))
  (fun h35 => avoid 5 1 9 4 8 0 6 (!k) (by decide) h13 h17 h35 h34 h8 h6 h36))))
  (fun h9 => avoid 5 1 9 0 6 4 8 (!k) (by decide) h13 h17 h9 h6 h32 h34 h38))))
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 4 0 1 2 3 6 k (by decide) h35 h4 h1 h10 h18 h27 h42)
  (fun h42 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => avoid 5 6 9 1 7 4 8 (!k) (by decide) h36 h42 h17 h15 h33 h34 h38)))
  (fun h27 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => avoid 7 2 1 0 4 9 3 k (by decide) h22 h10 h1 h4 h35 h30 h28)
  (fun h30 => avoid 5 1 9 3 6 4 8 (!k) (by decide) h13 h17 h30 h27 h32 h34 h38))
  (fun h28 => avoid 5 1 7 3 6 4 8 (!k) (by decide) h13 h15 h28 h27 h32 h34 h38)))
  (fun h35 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34)))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 8 1 2 3 4 k (by decide) h5 h8 h16 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 2 6) k
  (fun h21 => avoid 8 0 4 3 2 6 1 k (by decide) h8 h4 h25 h18 h21 h14 h16)
  (fun h21 => splitEdge (e 1 9) k
  (fun h17 => avoid 8 0 4 3 2 9 1 k (by decide) h8 h4 h25 h18 h24 h17 h16)
  (fun h17 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => avoid 7 1 2 3 4 0 5 k (by decide) h15 h10 h18 h25 h4 h5 h37)
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 2 5) k
  (fun h20 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 1 0 4 9 2 3 k (by decide) h13 h1 h4 h35 h24 h18 h26)
  (fun h26 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h35 => avoid 5 6 9 4 8 2 7 (!k) (by decide) h36 h42 h35 h34 h23 h22 h37)))
  (fun h15 => avoid 5 4 6 2 7 1 9 (!k) (by decide) h31 h32 h21 h22 h15 h17 h39)))
  (fun h13 => avoid 6 2 8 4 5 1 9 (!k) (by decide) h21 h23 h34 h31 h13 h17 h42)))))
  (fun h8 => r8 0 2 4 (by decide) h8 h23 h34))))
  (fun h24 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 8) k
  (fun h23 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h23 => r8 2 3 4 (by decide) h23 h29 h34))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h7 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 6 1 2 3 4 k (by decide) h9 h6 h14 h10 h18 h25 h35)
  (fun h9 => avoid 6 4 5 2 9 0 7 (!k) (by decide) h32 h31 h20 h24 h9 h7 h40)))))
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 1 5) k
  (fun h13 => avoid 7 0 5 1 2 3 4 k (by decide) h7 h5 h13 h10 h18 h25 h33)
  (fun h13 => splitEdge (e 0 8) k
  (fun h8 => avoid 7 0 8 1 2 3 4 k (by decide) h7 h8 h16 h10 h18 h25 h33)
  (fun h8 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h31 => avoid 6 0 8 4 5 2 7 (!k) (by decide) h6 h8 h34 h31 h20 h22 h40)))))
  (fun h7 => avoid 5 2 7 0 6 4 8 (!k) (by decide) h20 h22 h7 h6 h32 h34 h38)))
  (fun h35 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h6 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h7 => avoid 5 2 9 4 6 0 7 (!k) (by decide) h20 h24 h35 h32 h6 h7 h37)))
  (fun h40 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38))))
  (fun h33 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 6 1 2 3 4 0 9 k (by decide) h14 h10 h18 h25 h4 h9 h42)
  (fun h9 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 0 1 2 3 4 9 k (by decide) h6 h1 h10 h18 h25 h35 h42)
  (fun h35 => avoid 5 6 7 2 9 4 8 (!k) (by decide) h36 h40 h22 h24 h35 h34 h38)))
  (fun h6 => avoid 5 2 9 0 6 4 8 (!k) (by decide) h20 h24 h9 h6 h32 h34 h38))
  (fun h7 => avoid 5 2 9 0 7 4 6 (!k) (by decide) h20 h24 h9 h7 h33 h32 h36)))
  (fun h42 => avoid 5 6 9 2 7 4 8 (!k) (by decide) h36 h42 h24 h22 h33 h34 h38)))))))
  (fun h16 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h27 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 1 0 4 3 8 2 k (by decide) h14 h1 h4 h25 h29 h23 h21)
  (fun h29 => r8 1 3 4 (by decide) h16 h29 h34))
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h23 => r8 1 2 4 (by decide) h16 h23 h34))
  (fun h8 => r8 0 1 4 (by decide) h8 h16 h34)))))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 0 4 3 7 1 2 k (by decide) h6 h4 h25 h28 h15 h10 h21)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 1 0 4 3 6 2 k (by decide) h15 h1 h4 h25 h27 h21 h22)
  (fun h22 => r7 2 3 4 (by decide) h22 h28 h33))))
  (fun h15 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => avoid 6 2 1 0 4 8 3 k (by decide) h21 h10 h1 h4 h34 h29 h27)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => avoid 8 2 1 0 6 3 4 k (by decide) h23 h10 h1 h6 h27 h25 h34)
  (fun h23 => r8 1 2 3 (by decide) h16 h23 h29))))
  (fun h34 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h20 => r5 2 3 4 (by decide) h20 h26 h31))))
  (fun h13 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => avoid 5 0 1 2 3 4 9 k (by decide) h5 h1 h10 h18 h25 h35 h39)
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 6 0 4 9 1 2 3 k (by decide) h6 h4 h35 h17 h10 h18 h27)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => avoid 6 2 1 0 4 9 3 k (by decide) h21 h10 h1 h4 h35 h30 h27)
  (fun h30 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 3 4 0 1 2 6 k (by decide) h29 h25 h4 h1 h10 h21 h41)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => avoid 9 4 0 1 2 3 8 k (by decide) h35 h4 h1 h10 h18 h29 h45)
  (fun h45 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 3 4 0 1 2 6 k (by decide) h26 h25 h4 h1 h10 h21 h36)
  (fun h36 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h10 h18 h25 h33 h37)
  (fun h37 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h31 => splitEdge (e 3 7) k
  (fun h28 => avoid 6 2 1 0 4 7 3 k (by decide) h21 h10 h1 h4 h33 h28 h27)
  (fun h28 => avoid 5 4 6 1 9 3 7 (!k) (by decide) h31 h32 h14 h17 h30 h28 h37))))
  (fun h33 => avoid 5 6 8 4 7 1 9 (!k) (by decide) h36 h41 h34 h33 h15 h17 h39)))
  (fun h26 => avoid 8 4 6 1 5 3 9 (!k) (by decide) h34 h32 h14 h13 h26 h30 h45))))
  (fun h29 => avoid 5 1 6 4 8 3 9 (!k) (by decide) h13 h14 h32 h34 h29 h30 h39)))))
  (fun h35 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h20 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 1 2 3 4 0 5 k (by decide) h16 h10 h18 h25 h4 h5 h38)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 0 4 3 8 1 2 k (by decide) h5 h4 h25 h29 h16 h10 h20)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 0 4 3 9 1 2 k (by decide) h5 h4 h25 h30 h17 h10 h20)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38)))
  (fun h30 => avoid 5 1 6 4 9 3 8 (!k) (by decide) h13 h14 h32 h35 h30 h29 h38))
  (fun h28 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h13 h15 h28 h29 h34 h32 h36))))
  (fun h16 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 3 4 0 1 2 8 k (by decide) h26 h25 h4 h1 h10 h23 h38)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 3 4 0 1 2 8 k (by decide) h27 h25 h4 h1 h10 h23 h41)
  (fun h41 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h10 h18 h25 h33 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => avoid 5 6 7 1 9 4 8 (!k) (by decide) h36 h40 h15 h17 h35 h34 h38))
  (fun h39 => avoid 5 6 7 1 8 4 9 (!k) (by decide) h36 h40 h15 h16 h34 h35 h39)))
  (fun h33 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => avoid 9 1 2 3 4 0 5 k (by decide) h17 h10 h18 h25 h4 h5 h39)
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 3 4 0 1 2 9 k (by decide) h26 h25 h4 h1 h10 h24 h39)
  (fun h24 => r9 1 2 4 (by decide) h17 h24 h35)))
  (fun h39 => avoid 5 6 8 1 7 4 9 (!k) (by decide) h36 h41 h16 h15 h33 h35 h39)))))
  (fun h23 => r8 1 2 4 (by decide) h16 h23 h34)))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31)))))))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h36 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h26 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h21 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => avoid 5 1 2 3 4 0 7 k (by decide) h13 h10 h18 h25 h4 h7 h37)
  (fun h37 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => avoid 8 0 6 1 2 3 4 k (by decide) h8 h6 h14 h10 h18 h25 h34)
  (fun h34 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 7) k
  (fun h22 => avoid 7 0 4 3 5 1 2 k (by decide) h7 h4 h25 h26 h13 h10 h22)
  (fun h22 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h27 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => avoid 5 2 7 4 8 3 6 (!k) (by decide) h20 h22 h33 h34 h29 h27 h36)))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 7 8) k
  (fun h43 => avoid 7 0 1 2 3 4 8 k (by decide) h7 h1 h10 h18 h25 h34 h43)
  (fun h43 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 1 2 3 4 0 7 k (by decide) h14 h10 h18 h25 h4 h7 h40)
  (fun h40 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 0 6 1 2 3 4 k (by decide) h7 h6 h14 h10 h18 h25 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 6 1 2 3 k (by decide) h7 h4 h32 h14 h10 h18 h28)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 3 2 1 0 6 4 k (by decide) h29 h18 h10 h1 h6 h32 h34)
  (fun h29 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h21 h20 h5 h8 h29 h28 h40)))
  (fun h32 => avoid 7 4 6 2 5 0 8 (!k) (by decide) h33 h32 h21 h20 h5 h8 h43)))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 1 8) k
  (fun h16 => avoid 6 0 4 8 1 2 3 k (by decide) h6 h4 h34 h16 h10 h18 h27)
  (fun h16 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 3 4 0 1 2 7 k (by decide) h27 h25 h4 h1 h10 h22 h40)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h33 => avoid 6 1 8 0 5 4 7 (!k) (by decide) h14 h16 h8 h5 h31 h33 h40)))
  (fun h22 => avoid 5 0 8 1 6 2 7 (!k) (by decide) h5 h8 h16 h14 h21 h22 h37))))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h34 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 7 8) k
  (fun h43 => avoid 8 1 2 3 4 0 7 k (by decide) h16 h10 h18 h25 h4 h7 h43)
  (fun h43 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 8 1 k (by decide) h6 h4 h25 h18 h23 h16 h14)
  (fun h14 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 8 1 k (by decide) h7 h4 h25 h18 h23 h16 h15)
  (fun h15 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 8) k
  (fun h29 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34))
  (fun h20 => avoid 7 1 6 2 5 0 8 (!k) (by decide) h15 h14 h21 h20 h5 h8 h43))))
  (fun h23 => r8 0 2 4 (by decide) h8 h23 h34)))
  (fun h16 => r8 0 1 4 (by decide) h8 h16 h34)))))
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h31 => splitEdge (e 4 7) k
  (fun h33 => avoid 7 2 1 0 6 3 4 k (by decide) h22 h10 h1 h6 h27 h25 h33)
  (fun h33 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => r7 0 3 4 (by decide) h7 h28 h33))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 1 7) k
  (fun h15 => avoid 6 0 4 3 2 7 1 k (by decide) h6 h4 h25 h18 h22 h15 h14)
  (fun h15 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 1 0 4 7 2 3 k (by decide) h13 h1 h4 h33 h22 h18 h26)
  (fun h33 => r7 0 1 4 (by decide) h7 h15 h33))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 7 1 2 3 k (by decide) h6 h4 h33 h15 h10 h18 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 7 3 2 1 0 6 4 k (by decide) h28 h18 h10 h1 h6 h32 h33)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32)))
  (fun h33 => r7 0 2 4 (by decide) h7 h22 h33))
  (fun h28 => r7 0 2 3 (by decide) h7 h22 h28))
  (fun h15 => r7 0 1 2 (by decide) h7 h15 h22))))))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 5 6) k
  (fun h36 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => avoid 7 0 4 3 2 5 1 k (by decide) h7 h4 h25 h18 h20 h13 h15)
  (fun h15 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => avoid 5 1 0 7 2 3 4 k (by decide) h13 h1 h7 h22 h18 h25 h31)
  (fun h22 => r7 1 2 3 (by decide) h15 h22 h28))))
  (fun h7 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => avoid 5 1 0 4 3 8 2 k (by decide) h13 h1 h4 h25 h29 h23 h20)
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 1 0 4 5 2 3 k (by decide) h16 h1 h4 h31 h20 h18 h29)
  (fun h16 => r8 0 1 2 (by decide) h8 h16 h23))))
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 3 4 0 1 2 5 k (by decide) h30 h25 h4 h1 h10 h20 h39)
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h9 => splitEdge (e 2 9) k
  (fun h24 => avoid 5 1 0 4 3 9 2 k (by decide) h13 h1 h4 h25 h30 h24 h20)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 2 3 4 0 1 6 k (by decide) h23 h18 h25 h4 h1 h14 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => avoid 5 1 0 4 3 7 2 k (by decide) h13 h1 h4 h25 h28 h22 h20)
  (fun h28 => avoid 5 6 8 3 7 0 9 (!k) (by decide) h36 h41 h29 h28 h7 h9 h39)))
  (fun h22 => avoid 5 3 6 0 7 2 9 (!k) (by decide) h26 h27 h6 h7 h22 h24 h39))
  (fun h23 => avoid 5 3 8 2 9 0 6 (!k) (by decide) h26 h29 h23 h24 h9 h6 h36)))))
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => avoid 8 0 4 3 2 5 1 k (by decide) h8 h4 h25 h18 h20 h13 h16)
  (fun h16 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 2 3 4 0 1 7 k (by decide) h21 h18 h25 h4 h1 h15 h40)
  (fun h40 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 2 5 1 k (by decide) h9 h4 h25 h18 h20 h13 h17)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38)))
  (fun h17 => avoid 5 0 6 3 9 1 8 (!k) (by decide) h5 h6 h27 h30 h17 h16 h38))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h15 h16 h29 h27 h36))))
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => avoid 5 2 3 4 0 1 8 k (by decide) h20 h18 h25 h4 h1 h16 h38)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => avoid 6 2 3 4 0 1 8 k (by decide) h21 h18 h25 h4 h1 h16 h41)
  (fun h41 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 7 3 4 0 1 2 6 k (by decide) h28 h25 h4 h1 h10 h21 h40)
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => avoid 5 6 7 0 9 3 8 (!k) (by decide) h36 h40 h7 h9 h30 h29 h38))
  (fun h39 => avoid 5 6 7 0 8 3 9 (!k) (by decide) h36 h40 h7 h8 h29 h30 h39)))
  (fun h28 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => avoid 5 2 3 4 0 1 9 k (by decide) h20 h18 h25 h4 h1 h17 h39)
  (fun h17 => r9 0 1 3 (by decide) h9 h17 h30)))
  (fun h39 => avoid 5 6 8 0 7 3 9 (!k) (by decide) h36 h41 h8 h7 h28 h30 h39)))))
  (fun h16 => r8 0 1 3 (by decide) h8 h16 h29))))))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => avoid 8 0 4 3 6 1 2 k (by decide) h8 h4 h25 h27 h14 h10 h23)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => avoid 6 1 0 4 8 2 3 k (by decide) h14 h1 h4 h34 h23 h18 h27)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 2 1 0 4 6 3 k (by decide) h23 h10 h1 h4 h32 h27 h29)
  (fun h29 => r8 0 3 4 (by decide) h8 h29 h34))))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 0 7) k
  (fun h7 => avoid 7 0 4 3 6 1 2 k (by decide) h7 h4 h25 h27 h14 h10 h22)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => avoid 6 1 0 4 7 2 3 k (by decide) h14 h1 h4 h33 h22 h18 h27)
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 2 1 0 4 6 3 k (by decide) h22 h10 h1 h4 h32 h27 h28)
  (fun h28 => r7 0 3 4 (by decide) h7 h28 h33))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => avoid 9 2 3 4 0 1 5 k (by decide) h24 h18 h25 h4 h1 h13 h39)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => avoid 9 2 3 4 0 1 6 k (by decide) h24 h18 h25 h4 h1 h14 h42)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 4 3 6 1 2 k (by decide) h9 h4 h25 h27 h14 h10 h24)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => avoid 6 1 0 4 9 2 3 k (by decide) h14 h1 h4 h35 h24 h18 h27)
  (fun h35 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => avoid 8 4 0 1 2 3 6 k (by decide) h34 h4 h1 h10 h18 h27 h41)
  (fun h41 => splitEdge (e 0 7) k
  (fun h7 => avoid 6 3 2 1 0 7 4 k (by decide) h27 h18 h10 h1 h7 h33 h32)
  (fun h7 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => avoid 5 6 8 2 7 0 9 (!k) (by decide) h36 h41 h23 h22 h7 h9 h39))
  (fun h31 => avoid 6 2 7 0 5 4 9 (!k) (by decide) h21 h22 h7 h5 h31 h35 h42))))
  (fun h34 => avoid 5 0 6 2 8 4 9 (!k) (by decide) h5 h6 h21 h23 h34 h35 h39))
  (fun h33 => avoid 5 0 6 2 7 4 9 (!k) (by decide) h5 h6 h21 h22 h33 h35 h39))))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 5 6) k
  (fun h36 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h36 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 3 7) k
  (fun h28 => avoid 7 0 4 5 1 2 3 k (by decide) h7 h4 h31 h13 h10 h18 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => avoid 5 3 2 1 0 7 4 k (by decide) h26 h18 h10 h1 h7 h33 h31)
  (fun h33 => r7 2 3 4 (by decide) h22 h28 h33)))
  (fun h7 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => avoid 6 4 0 1 2 3 7 k (by decide) h32 h4 h1 h10 h18 h28 h40)
  (fun h40 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h10 h18 h25 h31 h38)
  (fun h38 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 3 8) k
  (fun h29 => avoid 8 0 4 5 1 2 3 k (by decide) h8 h4 h31 h13 h10 h18 h29)
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => avoid 9 0 4 5 1 2 3 k (by decide) h9 h4 h31 h13 h10 h18 h30)
  (fun h30 => avoid 5 0 6 2 9 3 8 (!k) (by decide) h5 h6 h21 h24 h30 h29 h38)))
  (fun h9 => avoid 5 6 7 0 9 2 8 (!k) (by decide) h36 h40 h7 h9 h24 h23 h38)))
  (fun h8 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => avoid 9 0 1 2 3 4 5 k (by decide) h9 h1 h10 h18 h25 h31 h39)
  (fun h9 => splitEdge (e 3 9) k
  (fun h30 => avoid 5 4 0 1 2 3 9 k (by decide) h31 h4 h1 h10 h18 h30 h39)
  (fun h30 => r9 0 2 3 (by decide) h9 h24 h30)))
  (fun h39 => avoid 5 6 7 0 8 2 9 (!k) (by decide) h36 h40 h7 h8 h23 h24 h39))))
  (fun h28 => r7 0 2 3 (by decide) h7 h22 h28)))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26))))
  (fun h31 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))))
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cert_light (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h9 : e 1 2 = k)
    (h16 : e 2 3 = k)
    (h22 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) k)
    (r6 : ban (row e 6) k)
    (r7 : ban (row e 7) k)
    (r8 : ban (row e 8) k)
    (h31 : e 5 6 = (!k)) : False :=
  splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 0 1 2 (by decide) h7 h14 h20)
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 1 3 (by decide) h7 h14 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 1 4 (by decide) h7 h14 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => avoid 5 4 7 3 6 2 8 (!k) (by decide) h27 h29 h25 h24 h19 h21 h33))
  (fun h12 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31))))
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31))
  (fun h23 => avoid 5 3 7 2 8 1 6 (!k) (by decide) h23 h25 h20 h21 h15 h13 h31))))
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 0 8 2 7 3 6 (!k) (by decide) h5 h8 h21 h20 h25 h24 h31)))
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32))
  (fun h28 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 0 8 2 7 3 6 (!k) (by decide) h5 h8 h21 h20 h25 h24 h31))))
  (fun h27 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))
  (fun h23 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h23 h25 h20 h21 h8 h6 h31))))))
  (fun h26 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31)))
  (fun h8 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31)))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 6 1 5 2 8 3 7 (!k) (by decide) h13 h12 h18 h21 h26 h25 h34))
  (fun h15 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))
  (fun h15 => avoid 5 1 8 3 7 4 6 (!k) (by decide) h12 h15 h26 h25 h29 h28 h31)))))
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))
  (fun h13 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31)))
  (fun h12 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31))
  (fun h24 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31)))
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 0 6 3 8 2 7 (!k) (by decide) h5 h6 h24 h26 h21 h20 h32))
  (fun h19 => avoid 5 0 6 2 8 3 7 (!k) (by decide) h5 h6 h19 h21 h26 h25 h32))
  (fun h13 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32)))))
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h12 h13 h6 h8 h26 h25 h32)))
  (fun h18 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31)))
  (fun h28 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31))
  (fun h19 => avoid 5 0 8 3 7 2 6 (!k) (by decide) h5 h8 h26 h25 h20 h19 h31)))))
  (fun h27 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 4 6 2 7 3 8 (!k) (by decide) h27 h28 h19 h20 h25 h26 h33)))
  (fun h5 => avoid 5 0 8 3 7 2 6 (!k) (by decide) h5 h8 h26 h25 h20 h19 h31)))
  (fun h13 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31)))
  (fun h6 => avoid 5 4 7 3 8 0 6 (!k) (by decide) h27 h29 h25 h26 h8 h6 h31)))
  (fun h21 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31)))
  (fun h8 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31)))
  (fun h19 => avoid 5 4 7 3 8 2 6 (!k) (by decide) h27 h29 h25 h26 h21 h19 h31))
  (fun h24 => avoid 5 4 7 2 8 3 6 (!k) (by decide) h27 h29 h20 h21 h26 h24 h31)))))
  (fun h30 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => avoid 6 0 5 4 8 3 7 (!k) (by decide) h6 h5 h27 h30 h26 h25 h34))
  (fun h21 => avoid 6 0 5 4 8 2 7 (!k) (by decide) h6 h5 h27 h30 h21 h20 h34))
  (fun h15 => avoid 6 0 5 1 8 4 7 (!k) (by decide) h6 h5 h12 h15 h30 h29 h34)))
  (fun h24 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h15 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31))
  (fun h8 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h19 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 4 8 3 7 2 6 (!k) (by decide) h27 h30 h26 h25 h20 h19 h31))
  (fun h15 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31))
  (fun h8 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31))))))
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h15 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31)))))
  (fun h5 => avoid 6 0 5 3 7 4 8 (!k) (by decide) h6 h5 h23 h25 h29 h30 h35)))
  (fun h8 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h21 => avoid 5 4 8 2 7 3 6 (!k) (by decide) h27 h30 h21 h20 h25 h24 h31))
  (fun h8 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h6 => avoid 6 0 5 3 7 4 8 (!k) (by decide) h6 h5 h23 h25 h29 h30 h35)))
  (fun h12 => avoid 6 1 5 3 7 4 8 (!k) (by decide) h13 h12 h23 h25 h29 h30 h35)))
  (fun h15 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h23 h25 h29 h30 h15 h13 h31)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 3 4 0 1 2 8 k (by decide) h24 h22 h4 h1 h9 h21 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31)))
  (fun h27 => avoid 6 2 7 3 5 4 8 (!k) (by decide) h19 h20 h25 h23 h27 h30 h35)))
  (fun h24 => avoid 5 3 6 2 7 4 8 (!k) (by decide) h23 h24 h19 h20 h29 h30 h33)))
  (fun h26 => avoid 5 3 8 4 7 2 6 (!k) (by decide) h23 h26 h30 h29 h20 h19 h31))
  (fun h21 => avoid 5 3 7 4 8 2 6 (!k) (by decide) h23 h25 h29 h30 h21 h19 h31))))
  (fun h18 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 6 2 5 3 7 4 8 (!k) (by decide) h19 h18 h23 h25 h29 h30 h35)))
  (fun h12 => avoid 6 1 5 2 7 4 8 (!k) (by decide) h13 h12 h18 h20 h29 h30 h35)))
  (fun h5 => avoid 6 0 5 2 7 4 8 (!k) (by decide) h6 h5 h18 h20 h29 h30 h35)))
  (fun h8 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h28 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h21 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 6 1 5 2 8 4 7 (!k) (by decide) h13 h12 h18 h21 h30 h29 h34))
  (fun h15 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h15 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31)))
  (fun h5 => avoid 7 2 5 0 6 4 8 (!k) (by decide) h20 h18 h5 h6 h28 h30 h36)))
  (fun h8 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h23 => avoid 5 3 7 2 8 4 6 (!k) (by decide) h23 h25 h20 h21 h30 h28 h31)))
  (fun h26 => avoid 5 2 7 3 8 4 6 (!k) (by decide) h18 h20 h25 h26 h30 h28 h31)))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => avoid 5 2 6 3 7 4 8 (!k) (by decide) h18 h19 h24 h25 h29 h30 h33)))
  (fun h12 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31))
  (fun h13 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 2 7 4 8 0 6 (!k) (by decide) h18 h20 h29 h30 h8 h6 h31)))
  (fun h21 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h18 h21 h30 h29 h25 h24 h31))
  (fun h26 => avoid 5 2 7 4 8 3 6 (!k) (by decide) h18 h20 h29 h30 h26 h24 h31))))))))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 7 8) k
  (fun h36 => avoid 8 1 2 3 4 0 7 k (by decide) h15 h9 h16 h22 h4 h7 h36)
  (fun h36 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => avoid 5 0 8 4 6 3 7 (!k) (by decide) h5 h8 h30 h28 h24 h25 h32))
  (fun h18 => avoid 5 2 6 4 8 3 7 (!k) (by decide) h18 h19 h28 h30 h26 h25 h32)))
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => avoid 5 3 8 4 6 2 7 (!k) (by decide) h23 h26 h30 h28 h19 h20 h32))
  (fun h5 => avoid 5 0 8 3 6 2 7 (!k) (by decide) h5 h8 h26 h24 h19 h20 h32))))))
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => avoid 6 0 8 3 5 4 7 (!k) (by decide) h6 h8 h26 h23 h27 h29 h34)))
  (fun h20 => avoid 6 0 8 3 5 2 7 (!k) (by decide) h6 h8 h26 h23 h18 h20 h34))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 0 6 3 8 4 7 (!k) (by decide) h5 h6 h24 h26 h30 h29 h32))
  (fun h19 => avoid 5 0 8 4 7 2 6 (!k) (by decide) h5 h8 h30 h29 h20 h19 h31))))
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => avoid 5 2 6 0 8 3 7 (!k) (by decide) h18 h19 h6 h8 h26 h25 h32)))
  (fun h27 => avoid 6 0 5 4 8 3 7 (!k) (by decide) h6 h5 h27 h30 h26 h25 h34))
  (fun h28 => avoid 5 0 6 4 8 3 7 (!k) (by decide) h5 h6 h28 h30 h26 h25 h32))))))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 6 1 7 2 5 3 8 (!k) (by decide) h13 h14 h20 h18 h23 h26 h35)))
  (fun h6 => avoid 5 3 8 0 6 1 7 (!k) (by decide) h23 h26 h8 h6 h13 h14 h32))
  (fun h29 => avoid 5 3 8 4 7 1 6 (!k) (by decide) h23 h26 h30 h29 h14 h13 h31))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31))
  (fun h25 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))))
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 1 7 2 6 3 8 (!k) (by decide) h12 h14 h20 h19 h24 h26 h33)))
  (fun h5 => avoid 6 3 8 0 5 1 7 (!k) (by decide) h24 h26 h8 h5 h12 h14 h34))
  (fun h29 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31)))))
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 1 7 2 6 4 8 (!k) (by decide) h12 h14 h20 h19 h28 h30 h33)))
  (fun h5 => avoid 6 4 7 1 5 0 8 (!k) (by decide) h28 h29 h14 h12 h5 h8 h35))
  (fun h24 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31))))
  (fun h25 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h12 h14 h25 h26 h30 h28 h31))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h25 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))))))
  (fun h21 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => avoid 7 3 5 4 6 0 8 (!k) (by decide) h25 h23 h27 h28 h6 h8 h36))
  (fun h30 => avoid 7 3 5 0 6 4 8 (!k) (by decide) h25 h23 h5 h6 h28 h30 h36)))
  (fun h20 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 0 6 4 8 2 7 (!k) (by decide) h5 h6 h28 h30 h21 h20 h32))
  (fun h26 => avoid 5 0 6 3 8 2 7 (!k) (by decide) h5 h6 h24 h26 h21 h20 h32))))))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34))
  (fun h8 => avoid 6 2 8 0 5 4 7 (!k) (by decide) h19 h21 h8 h5 h27 h29 h34)))
  (fun h25 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 6 2 8 4 5 3 7 (!k) (by decide) h19 h21 h30 h27 h23 h25 h34))
  (fun h8 => avoid 6 2 8 0 5 3 7 (!k) (by decide) h19 h21 h8 h5 h23 h25 h34)))))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 6 1 7 3 5 4 8 (!k) (by decide) h13 h14 h25 h23 h27 h30 h35))
  (fun h8 => avoid 6 1 7 3 5 0 8 (!k) (by decide) h13 h14 h25 h23 h5 h8 h35)))
  (fun h19 => avoid 5 3 7 1 6 2 8 (!k) (by decide) h23 h25 h14 h13 h19 h21 h33)))
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31))
  (fun h8 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31))))))))
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 1 2 3 4 0 7 k (by decide) h13 h9 h16 h22 h4 h7 h34)
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 0 8 2 7 4 6 (!k) (by decide) h5 h8 h21 h20 h29 h28 h31)))
  (fun h23 => avoid 7 4 6 3 5 2 8 (!k) (by decide) h29 h28 h24 h23 h18 h21 h36))
  (fun h26 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32))))
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => avoid 5 0 8 2 6 3 7 (!k) (by decide) h5 h8 h21 h19 h24 h25 h32)))
  (fun h27 => avoid 7 3 6 4 5 2 8 (!k) (by decide) h25 h24 h28 h27 h18 h21 h36))
  (fun h30 => avoid 5 2 8 4 6 3 7 (!k) (by decide) h18 h21 h30 h28 h24 h25 h32))))))
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 6 4 5 2 8 3 7 (!k) (by decide) h28 h27 h18 h21 h26 h25 h34))
  (fun h19 => avoid 6 2 5 4 8 3 7 (!k) (by decide) h19 h18 h27 h30 h26 h25 h34)))
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 6 4 5 3 8 2 7 (!k) (by decide) h28 h27 h23 h26 h21 h20 h34))
  (fun h24 => avoid 6 3 5 4 8 2 7 (!k) (by decide) h24 h23 h27 h30 h21 h20 h34)))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => avoid 6 0 5 2 8 4 7 (!k) (by decide) h6 h5 h18 h21 h30 h29 h34))
  (fun h25 => avoid 6 0 5 2 8 3 7 (!k) (by decide) h6 h5 h18 h21 h26 h25 h34)))))
  (fun h8 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 0 8 2 7 (!k) (by decide) h23 h24 h6 h8 h21 h20 h32)))
  (fun h28 => avoid 5 2 8 0 6 4 7 (!k) (by decide) h18 h21 h8 h6 h28 h29 h32))
  (fun h27 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 4 6 0 8 2 7 (!k) (by decide) h27 h28 h6 h8 h21 h20 h32)))
  (fun h29 => avoid 6 0 8 2 5 4 7 (!k) (by decide) h6 h8 h21 h18 h27 h29 h34)))
  (fun h23 => avoid 6 0 8 2 5 3 7 (!k) (by decide) h6 h8 h21 h18 h23 h25 h34))
  (fun h24 => avoid 5 2 8 0 6 3 7 (!k) (by decide) h18 h21 h8 h6 h24 h25 h32))))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => avoid 5 3 8 2 6 1 7 (!k) (by decide) h23 h26 h21 h19 h13 h14 h32))
  (fun h5 => avoid 5 0 8 2 6 1 7 (!k) (by decide) h5 h8 h21 h19 h13 h14 h32)))
  (fun h24 => avoid 5 2 8 3 6 1 7 (!k) (by decide) h18 h21 h26 h24 h13 h14 h32)))
  (fun h6 => avoid 5 2 8 0 6 1 7 (!k) (by decide) h18 h21 h8 h6 h13 h14 h32)))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h8 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31)))
  (fun h27 => avoid 5 4 8 2 7 1 6 (!k) (by decide) h27 h30 h21 h20 h14 h13 h31)))
  (fun h29 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))))))
  (fun h12 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 1 7 3 6 4 8 (!k) (by decide) h12 h14 h25 h24 h28 h30 h33))
  (fun h8 => avoid 5 1 7 3 6 0 8 (!k) (by decide) h12 h14 h25 h24 h6 h8 h33)))
  (fun h18 => avoid 6 3 7 1 5 2 8 (!k) (by decide) h24 h25 h14 h12 h18 h21 h35)))
  (fun h20 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31))
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31))))))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 5 1 6 3 7 4 8 (!k) (by decide) h12 h13 h24 h25 h29 h30 h33))
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))))
  (fun h26 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => avoid 5 0 6 1 7 3 8 (!k) (by decide) h5 h6 h13 h14 h25 h26 h33)))
  (fun h27 => avoid 6 1 5 4 7 3 8 (!k) (by decide) h13 h12 h27 h29 h25 h26 h35))
  (fun h28 => avoid 5 1 6 4 7 3 8 (!k) (by decide) h12 h13 h28 h29 h25 h26 h33))))
  (fun h18 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))
  (fun h26 => avoid 5 2 8 3 7 1 6 (!k) (by decide) h18 h21 h26 h25 h14 h13 h31)))))
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h26 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31)))
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h5 => avoid 5 0 8 2 7 1 6 (!k) (by decide) h5 h8 h21 h20 h14 h13 h31)))
  (fun h27 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h28 h27 h12 h14 h20 h21 h35))
  (fun h30 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31))))))
  (fun h19 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h9 h16 h22 h30 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 6 4 5 1 7 2 8 (!k) (by decide) h28 h27 h12 h14 h20 h21 h35)))
  (fun h23 => avoid 6 2 7 1 5 3 8 (!k) (by decide) h19 h20 h14 h12 h23 h26 h35))
  (fun h5 => avoid 6 2 7 1 5 0 8 (!k) (by decide) h19 h20 h14 h12 h5 h8 h35)))
  (fun h24 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31))
  (fun h6 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h25 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31))))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h8 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h24 => avoid 5 1 7 3 6 2 8 (!k) (by decide) h12 h14 h25 h24 h19 h21 h33)))
  (fun h26 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31)))
  (fun h27 => avoid 6 2 8 4 5 1 7 (!k) (by decide) h19 h21 h30 h27 h12 h14 h34)))
  (fun h28 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31)))
  (fun h29 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))))))
  (fun h15 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 3 (by decide) h7 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 3 4 (by decide) h7 h25 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32))
  (fun h30 => avoid 5 0 6 1 8 4 7 (!k) (by decide) h5 h6 h13 h15 h30 h29 h32))
  (fun h21 => avoid 5 0 6 1 8 2 7 (!k) (by decide) h5 h6 h13 h15 h21 h20 h32)))
  (fun h18 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h30 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31))
  (fun h26 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31))
  (fun h8 => avoid 5 2 7 1 8 0 6 (!k) (by decide) h18 h20 h14 h15 h8 h6 h31))))))
  (fun h19 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h26 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31))))
  (fun h6 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33))
  (fun h8 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => avoid 5 1 8 0 6 2 7 (!k) (by decide) h12 h15 h8 h6 h19 h20 h32)))
  (fun h5 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 2 7 1 8 (!k) (by decide) h23 h24 h19 h20 h14 h15 h33)))
  (fun h26 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31)))
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))
  (fun h6 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31)))
  (fun h12 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31)))))
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h24 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h26 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h21 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31)))
  (fun h8 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 4 7 2 6 1 8 (!k) (by decide) h27 h29 h20 h19 h13 h15 h33)))
  (fun h5 => avoid 5 0 8 1 7 2 6 (!k) (by decide) h5 h8 h15 h14 h20 h19 h31))
  (fun h6 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31)))
  (fun h30 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))
  (fun h21 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))))
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33)))
  (fun h6 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31)))
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h24 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33)))
  (fun h6 => avoid 5 1 8 0 6 4 7 (!k) (by decide) h12 h15 h8 h6 h28 h29 h32))
  (fun h5 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))))
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 4 6 2 7 1 8 (!k) (by decide) h27 h28 h19 h20 h14 h15 h33)))
  (fun h6 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33))))
  (fun h24 => avoid 5 1 8 3 6 4 7 (!k) (by decide) h12 h15 h26 h24 h28 h29 h32))
  (fun h23 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h21 => avoid 5 1 8 2 7 4 6 (!k) (by decide) h12 h15 h21 h20 h29 h28 h31))))
  (fun h18 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => avoid 5 2 7 4 6 1 8 (!k) (by decide) h18 h20 h29 h28 h13 h15 h33))
  (fun h19 => avoid 5 2 6 4 7 1 8 (!k) (by decide) h18 h19 h28 h29 h14 h15 h33)))
  (fun h5 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))
  (fun h6 => avoid 5 2 7 1 8 0 6 (!k) (by decide) h18 h20 h14 h15 h8 h6 h31)))
  (fun h21 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31))
  (fun h30 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => avoid 5 0 6 4 7 1 8 (!k) (by decide) h5 h6 h28 h29 h14 h15 h33))
  (fun h20 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33)))
  (fun h21 => avoid 5 0 6 2 8 1 7 (!k) (by decide) h5 h6 h19 h21 h15 h14 h32))))
  (fun h12 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => avoid 5 4 6 0 8 1 7 (!k) (by decide) h27 h28 h6 h8 h15 h14 h32))
  (fun h18 => avoid 5 2 6 0 8 1 7 (!k) (by decide) h18 h19 h6 h8 h15 h14 h32)))
  (fun h20 => avoid 5 1 7 2 6 0 8 (!k) (by decide) h12 h14 h20 h19 h6 h8 h33))))
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h18 h19 h28 h30 h15 h14 h32))
  (fun h5 => avoid 5 0 6 4 8 1 7 (!k) (by decide) h5 h6 h28 h30 h15 h14 h32)))
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))
  (fun h18 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 1 7 3 8 4 6 (!k) (by decide) h12 h14 h25 h26 h30 h28 h31))
  (fun h21 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31))
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31))))
  (fun h23 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31))
  (fun h8 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31))))))
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 6 1 7 (!k) (by decide) h18 h21 h8 h6 h13 h14 h32)))
  (fun h19 => avoid 6 2 5 0 8 1 7 (!k) (by decide) h19 h18 h5 h8 h15 h14 h34)))
  (fun h20 => avoid 6 1 7 2 5 0 8 (!k) (by decide) h13 h14 h20 h18 h5 h8 h35))))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => avoid 6 0 5 2 7 1 8 (!k) (by decide) h6 h5 h18 h20 h14 h15 h35)))
  (fun h8 => avoid 6 1 8 0 5 2 7 (!k) (by decide) h13 h15 h8 h5 h18 h20 h34))
  (fun h28 => avoid 5 2 7 1 8 4 6 (!k) (by decide) h18 h20 h14 h15 h30 h28 h31))))
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h21 => avoid 5 2 8 4 7 1 6 (!k) (by decide) h18 h21 h30 h29 h14 h13 h31))
  (fun h8 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31))))
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 2 6 1 8 3 7 (!k) (by decide) h18 h19 h13 h15 h26 h25 h32))
  (fun h6 => avoid 5 0 6 1 8 3 7 (!k) (by decide) h5 h6 h13 h15 h26 h25 h32))))))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => avoid 5 1 8 0 6 2 7 (!k) (by decide) h12 h15 h8 h6 h19 h20 h32))
  (fun h26 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31)))
  (fun h5 => avoid 5 0 6 2 7 1 8 (!k) (by decide) h5 h6 h19 h20 h14 h15 h33))))
  (fun h28 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 4 6 1 8 3 7 (!k) (by decide) h27 h28 h13 h15 h26 h25 h32))
  (fun h21 => avoid 5 4 6 1 8 2 7 (!k) (by decide) h27 h28 h13 h15 h21 h20 h32))))
  (fun h30 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => avoid 6 0 5 4 8 1 7 (!k) (by decide) h6 h5 h27 h30 h15 h14 h34)))
  (fun h18 => avoid 6 1 8 4 5 2 7 (!k) (by decide) h13 h15 h30 h27 h18 h20 h34))
  (fun h19 => avoid 5 4 8 1 7 2 6 (!k) (by decide) h27 h30 h15 h14 h20 h19 h31))))))
  (fun h29 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 3 4 0 1 2 8 k (by decide) h24 h22 h4 h1 h9 h21 h35)
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 6 2 5 4 7 1 8 (!k) (by decide) h19 h18 h27 h29 h14 h15 h35)))
  (fun h5 => avoid 6 1 7 4 5 0 8 (!k) (by decide) h13 h14 h29 h27 h5 h8 h35))
  (fun h6 => avoid 5 4 7 1 8 0 6 (!k) (by decide) h27 h29 h14 h15 h8 h6 h31))))
  (fun h21 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 3 4 0 1 2 6 k (by decide) h26 h22 h4 h1 h9 h19 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => avoid 6 0 5 4 7 1 8 (!k) (by decide) h6 h5 h27 h29 h14 h15 h35))))
  (fun h18 => avoid 6 1 8 2 5 4 7 (!k) (by decide) h13 h15 h21 h18 h27 h29 h34)))
  (fun h20 => avoid 5 4 7 2 8 1 6 (!k) (by decide) h27 h29 h20 h21 h15 h13 h31))
  (fun h19 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31)))
  (fun h26 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31))))
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31)))
  (fun h6 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h26 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => avoid 5 2 7 3 8 1 6 (!k) (by decide) h18 h20 h25 h26 h15 h13 h31)))
  (fun h27 => avoid 5 4 6 1 8 3 7 (!k) (by decide) h27 h28 h13 h15 h26 h25 h32)))
  (fun h29 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h5 => avoid 6 0 5 3 7 1 8 (!k) (by decide) h6 h5 h23 h25 h14 h15 h35)))
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))
  (fun h27 => avoid 5 4 7 3 8 1 6 (!k) (by decide) h27 h29 h25 h26 h15 h13 h31)))
  (fun h18 => avoid 6 2 5 3 8 1 7 (!k) (by decide) h19 h18 h23 h26 h15 h14 h34)))
  (fun h20 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31)))))
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 0 1 2 3 4 6 k (by decide) h7 h1 h9 h16 h22 h28 h34)
  (fun h34 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 6 2 5 3 7 1 8 (!k) (by decide) h19 h18 h23 h25 h14 h15 h35)))
  (fun h5 => avoid 6 0 5 3 7 1 8 (!k) (by decide) h6 h5 h23 h25 h14 h15 h35)))
  (fun h8 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h27 => avoid 6 1 8 4 5 3 7 (!k) (by decide) h13 h15 h30 h27 h23 h25 h34)))
  (fun h28 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))))
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 0 1 2 3 4 5 k (by decide) h7 h1 h9 h16 h22 h27 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => avoid 5 3 7 4 8 1 6 (!k) (by decide) h23 h25 h29 h30 h15 h13 h31)))
  (fun h20 => avoid 5 3 6 2 7 1 8 (!k) (by decide) h23 h24 h19 h20 h14 h15 h33))
  (fun h21 => avoid 5 3 7 1 8 2 6 (!k) (by decide) h23 h25 h14 h15 h21 h19 h31))))
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h21 => avoid 5 1 8 2 7 3 6 (!k) (by decide) h12 h15 h21 h20 h25 h24 h31)))
  (fun h29 => avoid 5 3 6 4 7 1 8 (!k) (by decide) h23 h24 h28 h29 h14 h15 h33))
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))))
  (fun h6 => avoid 5 0 6 3 7 1 8 (!k) (by decide) h5 h6 h24 h25 h14 h15 h33)))
  (fun h8 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31))))
  (fun h6 => avoid 5 1 8 0 6 3 7 (!k) (by decide) h12 h15 h8 h6 h24 h25 h32)))
  (fun h5 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h19 => avoid 5 2 6 3 7 1 8 (!k) (by decide) h18 h19 h24 h25 h14 h15 h33)))
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 4 7) k
  (fun h29 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h29 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31)))
  (fun h6 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32)))
  (fun h12 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h28 => avoid 5 1 8 3 7 4 6 (!k) (by decide) h12 h15 h26 h25 h29 h28 h31))
  (fun h30 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31))))
  (fun h19 => avoid 5 2 6 3 8 1 7 (!k) (by decide) h18 h19 h24 h26 h15 h14 h32))
  (fun h20 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31)))
  (fun h21 => avoid 5 2 8 1 7 3 6 (!k) (by decide) h18 h21 h15 h14 h25 h24 h31))))
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 0 1 2 3 4 8 k (by decide) h7 h1 h9 h16 h22 h30 h36)
  (fun h36 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 0 8) k
  (fun h8 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h8 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 1 7 3 6 2 8 (!k) (by decide) h12 h14 h25 h24 h19 h21 h33))
  (fun h6 => avoid 5 1 7 3 6 0 8 (!k) (by decide) h12 h14 h25 h24 h6 h8 h33)))
  (fun h18 => avoid 5 2 8 1 7 3 6 (!k) (by decide) h18 h21 h15 h14 h25 h24 h31))))
  (fun h5 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h26 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 0 2 4 (by decide) h7 h20 h29)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 1 2 3 4 0 7 k (by decide) h12 h9 h16 h22 h4 h7 h32)
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31)))
  (fun h6 => avoid 5 0 6 3 8 1 7 (!k) (by decide) h5 h6 h24 h26 h15 h14 h32))))
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 0 8) k
  (fun h8 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h8 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h19 => avoid 5 1 8 3 7 2 6 (!k) (by decide) h12 h15 h26 h25 h20 h19 h31))
  (fun h21 => avoid 5 1 7 2 8 3 6 (!k) (by decide) h12 h14 h20 h21 h26 h24 h31)))
  (fun h18 => avoid 5 2 7 1 8 3 6 (!k) (by decide) h18 h20 h14 h15 h26 h24 h31)))
  (fun h29 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h28 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h5 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 5) k
  (fun h12 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h12 => avoid 7 3 6 4 5 1 8 (!k) (by decide) h25 h24 h28 h27 h12 h15 h36))
  (fun h8 => avoid 5 0 8 1 7 3 6 (!k) (by decide) h5 h8 h15 h14 h25 h24 h31)))
  (fun h33 => avoid 5 4 6 3 7 1 8 (!k) (by decide) h27 h28 h24 h25 h14 h15 h33))))
  (fun h30 => avoid 5 4 8 1 7 3 6 (!k) (by decide) h27 h30 h15 h14 h25 h24 h31)))))))
  (fun h7 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 2 (by decide) h8 h15 h21)
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 0 2 3 (by decide) h8 h21 h26)
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 0 2 4 (by decide) h8 h21 h30)
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 2 6 4 8 3 7 (!k) (by decide) h18 h19 h28 h30 h26 h25 h32))
  (fun h29 => avoid 5 2 6 3 8 4 7 (!k) (by decide) h18 h19 h24 h26 h30 h29 h32)))
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 1 8 3 6 4 7 (!k) (by decide) h12 h15 h26 h24 h28 h29 h32))
  (fun h20 => avoid 5 1 8 3 6 2 7 (!k) (by decide) h12 h15 h26 h24 h19 h20 h32))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31))
  (fun h25 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))))))
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h18 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 6 0 7 2 5 4 8 (!k) (by decide) h6 h7 h20 h18 h27 h30 h35))
  (fun h25 => avoid 5 4 8 3 7 0 6 (!k) (by decide) h27 h30 h26 h25 h7 h6 h31))))
  (fun h23 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h19 => avoid 6 2 7 0 5 3 8 (!k) (by decide) h19 h20 h7 h5 h23 h26 h35)))
  (fun h28 => avoid 5 3 8 4 6 0 7 (!k) (by decide) h23 h26 h30 h28 h6 h7 h32)))
  (fun h18 => avoid 6 0 7 2 5 3 8 (!k) (by decide) h6 h7 h20 h18 h23 h26 h35)))
  (fun h29 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h23 h26 h30 h29 h7 h6 h31)))
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h25 => avoid 5 1 8 3 7 0 6 (!k) (by decide) h12 h15 h26 h25 h7 h6 h31)))))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 1 8 3 5 4 7 (!k) (by decide) h13 h15 h26 h23 h27 h29 h34)))
  (fun h20 => avoid 6 1 8 3 5 2 7 (!k) (by decide) h13 h15 h26 h23 h18 h20 h34)))
  (fun h6 => avoid 5 3 8 1 6 0 7 (!k) (by decide) h23 h26 h15 h13 h6 h7 h32))))
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 5 1 6 3 8 4 7 (!k) (by decide) h12 h13 h24 h26 h30 h29 h32))
  (fun h19 => avoid 5 1 8 4 7 2 6 (!k) (by decide) h12 h15 h30 h29 h20 h19 h31))))
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => avoid 5 2 6 1 8 3 7 (!k) (by decide) h18 h19 h13 h15 h26 h25 h32)))
  (fun h27 => avoid 6 1 5 4 8 3 7 (!k) (by decide) h13 h12 h27 h30 h26 h25 h34))
  (fun h28 => avoid 5 1 6 4 8 3 7 (!k) (by decide) h12 h13 h28 h30 h26 h25 h32))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h25 => avoid 5 1 8 3 7 0 6 (!k) (by decide) h12 h15 h26 h25 h7 h6 h31)))))
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h25 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => avoid 5 2 6 4 8 1 7 (!k) (by decide) h18 h19 h28 h30 h15 h14 h32)))
  (fun h20 => avoid 5 1 7 2 6 4 8 (!k) (by decide) h12 h14 h20 h19 h28 h30 h33))))
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 3 8 1 7 4 6 (!k) (by decide) h23 h26 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 3 8 1 7 2 6 (!k) (by decide) h23 h26 h15 h14 h20 h19 h31))
  (fun h25 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))
  (fun h5 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h19 => avoid 5 2 6 0 7 1 8 (!k) (by decide) h18 h19 h6 h7 h14 h15 h33)))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h27 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31))
  (fun h23 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => avoid 5 3 6 4 8 1 7 (!k) (by decide) h23 h24 h28 h30 h15 h14 h32)))
  (fun h19 => avoid 5 2 6 3 8 1 7 (!k) (by decide) h18 h19 h24 h26 h15 h14 h32)))
  (fun h6 => avoid 5 1 8 3 6 0 7 (!k) (by decide) h12 h15 h26 h24 h6 h7 h32)))
  (fun h29 => avoid 5 1 7 4 8 3 6 (!k) (by decide) h12 h14 h29 h30 h26 h24 h31)))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 4 8 3 6 1 7 (!k) (by decide) h27 h30 h26 h24 h13 h14 h32))
  (fun h28 => avoid 5 4 6 3 8 1 7 (!k) (by decide) h27 h28 h24 h26 h15 h14 h32)))
  (fun h6 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31))
  (fun h29 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h5 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))))))
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 3 (by decide) h8 h15 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 3 4 (by decide) h8 h26 h30)
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => avoid 5 3 6 1 8 2 7 (!k) (by decide) h23 h24 h13 h15 h21 h20 h32)))
  (fun h25 => avoid 5 1 8 2 6 3 7 (!k) (by decide) h12 h15 h21 h19 h24 h25 h32)))
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 5 4 8 1 6 3 7 (!k) (by decide) h27 h30 h15 h13 h24 h25 h32))
  (fun h20 => avoid 5 4 8 1 6 2 7 (!k) (by decide) h27 h30 h15 h13 h19 h20 h32))))
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31))
  (fun h14 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31))))))
  (fun h6 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 0 1 2 3 4 5 k (by decide) h8 h1 h9 h16 h22 h27 h33)
  (fun h33 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 6 0 7 3 5 1 8 (!k) (by decide) h6 h7 h25 h23 h12 h15 h35)))
  (fun h20 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h18 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 0 7 2 8 (!k) (by decide) h23 h24 h6 h7 h20 h21 h33)))
  (fun h13 => avoid 5 2 7 0 6 1 8 (!k) (by decide) h18 h20 h7 h6 h13 h15 h33))
  (fun h12 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h14 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31))))
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 4 8 2 7 0 6 (!k) (by decide) h27 h30 h21 h20 h7 h6 h31))
  (fun h14 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31)))))
  (fun h28 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => avoid 6 4 8 2 5 1 7 (!k) (by decide) h28 h30 h21 h18 h12 h14 h34))
  (fun h20 => avoid 6 4 8 1 5 2 7 (!k) (by decide) h28 h30 h15 h12 h18 h20 h34))))
  (fun h6 => avoid 5 1 8 4 6 0 7 (!k) (by decide) h12 h15 h30 h28 h6 h7 h32)))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 3 7 2 8 4 6 (!k) (by decide) h23 h25 h20 h21 h30 h28 h31)))
  (fun h12 => avoid 6 4 5 1 8 2 7 (!k) (by decide) h28 h27 h12 h15 h21 h20 h34)))
  (fun h14 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => avoid 5 3 7 1 8 4 6 (!k) (by decide) h23 h25 h14 h15 h30 h28 h31)))
  (fun h20 => avoid 5 1 7 2 8 4 6 (!k) (by decide) h12 h14 h20 h21 h30 h28 h31)))
  (fun h18 => avoid 6 4 5 2 8 1 7 (!k) (by decide) h28 h27 h18 h21 h15 h14 h34))))
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 4 8 2 7 0 6 (!k) (by decide) h27 h30 h21 h20 h7 h6 h31))
  (fun h14 => avoid 5 4 8 1 7 0 6 (!k) (by decide) h27 h30 h15 h14 h7 h6 h31)))))
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31))
  (fun h14 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31))))
  (fun h29 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => avoid 5 3 6 1 8 4 7 (!k) (by decide) h23 h24 h13 h15 h30 h29 h32)))
  (fun h25 => avoid 5 1 8 4 7 3 6 (!k) (by decide) h12 h15 h30 h29 h25 h24 h31)))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => avoid 5 2 8 4 7 3 6 (!k) (by decide) h18 h21 h30 h29 h25 h24 h31))
  (fun h14 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 2 7 4 8 1 6 (!k) (by decide) h18 h20 h29 h30 h15 h13 h31)))))
  (fun h5 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31)))
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h24 => avoid 5 3 6 0 7 4 8 (!k) (by decide) h23 h24 h6 h7 h29 h30 h33)))
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))))
  (fun h18 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31))
  (fun h12 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31)))
  (fun h19 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => avoid 5 3 6 2 8 4 7 (!k) (by decide) h23 h24 h19 h21 h30 h29 h32))
  (fun h13 => avoid 5 2 6 1 8 4 7 (!k) (by decide) h18 h19 h13 h15 h30 h29 h32)))
  (fun h14 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))))
  (fun h6 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31)))
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 1 8 2 6 4 7 (!k) (by decide) h12 h15 h21 h19 h28 h29 h32))
  (fun h13 => avoid 5 1 6 2 8 4 7 (!k) (by decide) h12 h13 h19 h21 h30 h29 h32)))
  (fun h6 => avoid 5 1 8 4 7 0 6 (!k) (by decide) h12 h15 h30 h29 h7 h6 h31))
  (fun h14 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))
  (fun h5 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31))))))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h27 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 4 6 2 8 3 7 (!k) (by decide) h27 h28 h19 h21 h26 h25 h32)))
  (fun h29 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34)))
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 0 1 2 3 4 8 k (by decide) h6 h1 h9 h16 h22 h30 h35)
  (fun h35 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 1 5 4 7 3 8 (!k) (by decide) h13 h12 h27 h29 h25 h26 h35)))
  (fun h30 => avoid 6 1 5 4 8 3 7 (!k) (by decide) h13 h12 h27 h30 h26 h25 h34)))
  (fun h20 => avoid 6 1 5 3 8 2 7 (!k) (by decide) h13 h12 h23 h26 h21 h20 h34))))
  (fun h6 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 6 0 7 4 5 3 8 (!k) (by decide) h6 h7 h29 h27 h23 h26 h35)))
  (fun h13 => avoid 7 0 6 1 5 3 8 (!k) (by decide) h7 h6 h13 h12 h23 h26 h36))
  (fun h20 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h23 h26 h21 h20 h7 h6 h31)))))
  (fun h14 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => splitEdge (e 4 6) k
  (fun h28 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h28 => splitEdge (e 7 8) k
  (fun h36 => splitEdge (e 4 7) k
  (fun h29 => avoid 8 0 1 2 3 4 7 k (by decide) h8 h1 h9 h16 h22 h29 h36)
  (fun h29 => splitEdge (e 1 8) k
  (fun h15 => avoid 7 2 3 4 0 1 8 k (by decide) h20 h16 h22 h4 h1 h15 h36)
  (fun h15 => avoid 5 4 7 1 8 3 6 (!k) (by decide) h27 h29 h14 h15 h26 h24 h31)))
  (fun h36 => avoid 7 1 5 4 6 3 8 (!k) (by decide) h14 h12 h27 h28 h24 h26 h36))))
  (fun h20 => avoid 5 3 8 2 7 1 6 (!k) (by decide) h23 h26 h21 h20 h14 h13 h31)))
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => avoid 6 0 7 1 5 3 8 (!k) (by decide) h6 h7 h14 h12 h23 h26 h35))
  (fun h15 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => splitEdge (e 4 7) k
  (fun h29 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 4 7 1 8 2 6 (!k) (by decide) h27 h29 h14 h15 h21 h19 h31))
  (fun h30 => avoid 5 1 7 4 8 2 6 (!k) (by decide) h12 h14 h29 h30 h21 h19 h31)))
  (fun h34 => avoid 6 2 8 3 5 1 7 (!k) (by decide) h19 h21 h26 h23 h12 h14 h34))
  (fun h6 => avoid 5 3 8 2 6 0 7 (!k) (by decide) h23 h26 h21 h19 h6 h7 h32)))
  (fun h25 => avoid 5 1 7 3 8 2 6 (!k) (by decide) h12 h14 h25 h26 h21 h19 h31)))))))
  (fun h18 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 4 8 3 6 2 7 (!k) (by decide) h27 h30 h26 h24 h19 h20 h32))
  (fun h15 => avoid 5 3 6 1 8 2 7 (!k) (by decide) h23 h24 h13 h15 h21 h20 h32)))
  (fun h29 => avoid 6 2 8 3 5 4 7 (!k) (by decide) h19 h21 h26 h23 h27 h29 h34))))
  (fun h12 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 1 6 3 8 2 7 (!k) (by decide) h12 h13 h24 h26 h21 h20 h32))
  (fun h25 => avoid 5 1 6 2 8 3 7 (!k) (by decide) h12 h13 h19 h21 h26 h25 h32)))))
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 4 7) k
  (fun h29 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h27 => avoid 6 1 7 4 5 2 8 (!k) (by decide) h13 h14 h29 h27 h18 h21 h35)))
  (fun h32 => avoid 5 2 8 3 6 1 7 (!k) (by decide) h18 h21 h26 h24 h13 h14 h32))
  (fun h25 => avoid 5 2 8 3 7 1 6 (!k) (by decide) h18 h21 h26 h25 h14 h13 h31)))))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 0 1 2 3 4 7 k (by decide) h6 h1 h9 h16 h22 h29 h34)
  (fun h34 => splitEdge (e 7 8) k
  (fun h36 => avoid 8 0 1 2 3 4 7 k (by decide) h8 h1 h9 h16 h22 h29 h36)
  (fun h36 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => avoid 5 1 8 3 6 2 7 (!k) (by decide) h12 h15 h26 h24 h19 h20 h32))))
  (fun h30 => avoid 6 4 8 3 5 2 7 (!k) (by decide) h28 h30 h26 h23 h18 h20 h34))
  (fun h13 => avoid 6 1 5 3 8 2 7 (!k) (by decide) h13 h12 h23 h26 h21 h20 h34)))
  (fun h14 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h24 => avoid 6 3 8 2 5 1 7 (!k) (by decide) h24 h26 h21 h18 h12 h14 h34))
  (fun h19 => avoid 6 2 8 3 5 1 7 (!k) (by decide) h19 h21 h26 h23 h12 h14 h34)))))
  (fun h27 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h19 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => avoid 6 4 5 3 8 2 7 (!k) (by decide) h28 h27 h23 h26 h21 h20 h34)))
  (fun h12 => avoid 7 1 5 4 6 2 8 (!k) (by decide) h14 h12 h27 h28 h19 h21 h36)))
  (fun h13 => avoid 7 1 6 4 5 2 8 (!k) (by decide) h14 h13 h28 h27 h18 h21 h36)))
  (fun h25 => avoid 6 4 5 2 8 3 7 (!k) (by decide) h28 h27 h18 h21 h26 h25 h34))))))
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 1 2 3 4 0 8 k (by decide) h14 h9 h16 h22 h4 h8 h36)
  (fun h36 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 3 8 2 7 4 6 (!k) (by decide) h23 h26 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 7 4 6 1 5 2 8 (!k) (by decide) h29 h28 h13 h12 h18 h21 h36))))
  (fun h24 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32)))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 1 2 3 4 0 6 k (by decide) h15 h9 h16 h22 h4 h6 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 6) k
  (fun h19 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h19 => avoid 5 3 8 2 6 4 7 (!k) (by decide) h23 h26 h21 h19 h28 h29 h32))
  (fun h24 => avoid 5 2 8 3 6 4 7 (!k) (by decide) h18 h21 h26 h24 h28 h29 h32)))
  (fun h20 => avoid 5 3 8 2 7 4 6 (!k) (by decide) h23 h26 h21 h20 h29 h28 h31)))
  (fun h12 => avoid 6 4 7 1 5 2 8 (!k) (by decide) h28 h29 h14 h12 h18 h21 h35)))
  (fun h15 => avoid 5 2 8 1 7 4 6 (!k) (by decide) h18 h21 h15 h14 h29 h28 h31)))
  (fun h25 => avoid 5 2 8 3 7 4 6 (!k) (by decide) h18 h21 h26 h25 h29 h28 h31))))
  (fun h6 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h33 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h19 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h19 => avoid 5 1 7 0 6 2 8 (!k) (by decide) h12 h14 h7 h6 h19 h21 h33))
  (fun h13 => avoid 5 1 6 0 7 2 8 (!k) (by decide) h12 h13 h6 h7 h20 h21 h33)))
  (fun h23 => avoid 5 3 8 2 7 0 6 (!k) (by decide) h23 h26 h21 h20 h7 h6 h31))))
  (fun h15 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31)))
  (fun h24 => avoid 5 2 8 3 6 0 7 (!k) (by decide) h18 h21 h26 h24 h6 h7 h32)))
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 1 2 3 4 0 8 k (by decide) h13 h9 h16 h22 h4 h8 h35)
  (fun h35 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => avoid 5 1 8 2 7 0 6 (!k) (by decide) h12 h15 h21 h20 h7 h6 h31)))
  (fun h27 => avoid 6 0 7 4 5 2 8 (!k) (by decide) h6 h7 h29 h27 h18 h21 h35)))
  (fun h13 => avoid 5 2 8 1 6 0 7 (!k) (by decide) h18 h21 h15 h13 h6 h7 h32)))
  (fun h14 => avoid 5 2 8 1 7 0 6 (!k) (by decide) h18 h21 h15 h14 h7 h6 h31)))
  (fun h30 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31)))
  (fun h25 => avoid 5 2 8 3 7 0 6 (!k) (by decide) h18 h21 h26 h25 h7 h6 h31))))
  (fun h5 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => avoid 5 0 7 1 6 4 8 (!k) (by decide) h5 h7 h14 h13 h28 h30 h33)))
  (fun h18 => avoid 6 4 8 2 5 0 7 (!k) (by decide) h28 h30 h21 h18 h5 h7 h34)))
  (fun h25 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))
  (fun h20 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h15 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 0 7 4 6 1 8 (!k) (by decide) h5 h7 h29 h28 h13 h15 h33)))
  (fun h30 => avoid 5 1 8 4 6 0 7 (!k) (by decide) h12 h15 h30 h28 h6 h7 h32)))
  (fun h23 => avoid 5 3 8 1 6 0 7 (!k) (by decide) h23 h26 h15 h13 h6 h7 h32)))
  (fun h18 => avoid 6 1 8 2 5 0 7 (!k) (by decide) h13 h15 h21 h18 h5 h7 h34)))
  (fun h25 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31))
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31))))))
  (fun h24 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 1 2 3 4 0 8 k (by decide) h12 h9 h16 h22 h4 h8 h33)
  (fun h33 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 0 7 4 6 3 8 (!k) (by decide) h5 h7 h29 h28 h24 h26 h33)))
  (fun h12 => avoid 6 3 8 1 5 0 7 (!k) (by decide) h24 h26 h15 h12 h5 h7 h34))
  (fun h13 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h30 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))))
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 6 8) k
  (fun h35 => avoid 6 2 3 4 0 1 8 k (by decide) h19 h16 h22 h4 h1 h15 h35)
  (fun h35 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 0 7 1 6 3 8 (!k) (by decide) h5 h7 h14 h13 h24 h26 h33)))
  (fun h18 => avoid 6 3 7 0 5 2 8 (!k) (by decide) h24 h25 h7 h5 h18 h21 h35))
  (fun h28 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31)))
  (fun h29 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31))))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h20 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h19 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h30 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31)))
  (fun h15 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31)))
  (fun h20 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 4 0 1 2 3 6 k (by decide) h30 h4 h1 h9 h16 h24 h35)
  (fun h35 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => r8 0 1 4 (by decide) h8 h15 h30)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 6 4 5 0 7 2 8 (!k) (by decide) h28 h27 h5 h7 h20 h21 h35)))
  (fun h12 => avoid 6 2 7 0 5 1 8 (!k) (by decide) h19 h20 h7 h5 h12 h15 h35))
  (fun h13 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h23 => avoid 6 2 7 0 5 3 8 (!k) (by decide) h19 h20 h7 h5 h23 h26 h35)))
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 4 0 1 2 3 7 k (by decide) h28 h4 h1 h9 h16 h25 h34)
  (fun h34 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 0 1 2 3 4 6 k (by decide) h8 h1 h9 h16 h22 h28 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 6 1 5 0 7 2 8 (!k) (by decide) h13 h12 h5 h7 h20 h21 h35))))
  (fun h27 => avoid 6 2 8 4 5 0 7 (!k) (by decide) h19 h21 h30 h27 h5 h7 h34))
  (fun h23 => avoid 6 2 8 3 5 0 7 (!k) (by decide) h19 h21 h26 h23 h5 h7 h34)))
  (fun h28 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h24 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h25 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31))))))
  (fun h8 => splitEdge (e 2 6) k
  (fun h19 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 3 (by decide) h6 h19 h24)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 3 (by decide) h13 h19 h24)
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 2 3 4 (by decide) h19 h24 h28)
  (fun h28 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 5 1 6 4 8 0 7 (!k) (by decide) h12 h13 h28 h30 h8 h7 h32))
  (fun h26 => avoid 5 1 6 0 8 3 7 (!k) (by decide) h12 h13 h6 h8 h26 h25 h32))
  (fun h21 => avoid 5 1 6 0 8 2 7 (!k) (by decide) h12 h13 h6 h8 h21 h20 h32)))
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 3 7 2 8 0 6 (!k) (by decide) h23 h25 h20 h21 h8 h6 h31))
  (fun h30 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h15 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))
  (fun h18 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 2 7 3 8 0 6 (!k) (by decide) h18 h20 h25 h26 h8 h6 h31))
  (fun h30 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31))
  (fun h15 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))))
  (fun h29 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31))))
  (fun h25 => avoid 5 3 7 4 6 0 8 (!k) (by decide) h23 h25 h29 h28 h6 h8 h33))
  (fun h26 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h12 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33)))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h5 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31)))
  (fun h20 => avoid 5 2 7 4 6 0 8 (!k) (by decide) h18 h20 h29 h28 h6 h8 h33))
  (fun h12 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33)))
  (fun h23 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h21 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31)))
  (fun h15 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 5) k
  (fun h18 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))
  (fun h32 => avoid 5 0 8 1 6 4 7 (!k) (by decide) h5 h8 h15 h13 h28 h29 h32)))
  (fun h12 => avoid 5 1 8 0 7 4 6 (!k) (by decide) h12 h15 h8 h7 h29 h28 h31))
  (fun h27 => avoid 5 4 7 0 8 1 6 (!k) (by decide) h27 h29 h7 h8 h15 h13 h31))))
  (fun h14 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 5) k
  (fun h18 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31)))
  (fun h20 => avoid 5 2 7 1 6 0 8 (!k) (by decide) h18 h20 h14 h13 h6 h8 h33))
  (fun h21 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))
  (fun h29 => avoid 5 1 6 4 7 0 8 (!k) (by decide) h12 h13 h28 h29 h7 h8 h33))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 0 8 1 7 4 6 (!k) (by decide) h5 h8 h15 h14 h29 h28 h31))
  (fun h20 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h18 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))))
  (fun h25 => avoid 5 3 7 1 6 0 8 (!k) (by decide) h23 h25 h14 h13 h6 h8 h33)))
  (fun h26 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31)))
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 3 5) k
  (fun h23 => avoid 8 4 0 1 2 3 5 k (by decide) h30 h4 h1 h9 h16 h23 h33)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h18 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))
  (fun h26 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31)))
  (fun h33 => avoid 5 4 6 1 7 0 8 (!k) (by decide) h27 h28 h13 h14 h7 h8 h33)))
  (fun h30 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31)))
  (fun h32 => avoid 5 0 8 4 6 1 7 (!k) (by decide) h5 h8 h30 h28 h13 h14 h32)))
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h12 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))))))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 3 4 0 1 2 6 k (by decide) h26 h22 h4 h1 h9 h19 h35)
  (fun h35 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 3 4 0 1 2 6 k (by decide) h25 h22 h4 h1 h9 h19 h34)
  (fun h34 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31))))
  (fun h29 => avoid 6 1 5 4 7 0 8 (!k) (by decide) h13 h12 h27 h29 h7 h8 h35))
  (fun h30 => avoid 6 1 5 4 8 0 7 (!k) (by decide) h13 h12 h27 h30 h8 h7 h34))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 6 4 5 0 8 2 7 (!k) (by decide) h28 h27 h5 h8 h21 h20 h34)))
  (fun h14 => avoid 6 4 5 1 7 0 8 (!k) (by decide) h28 h27 h12 h14 h7 h8 h35))
  (fun h15 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h28 h27 h12 h15 h8 h7 h34))))))
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 6 3 5 4 7 0 8 (!k) (by decide) h24 h23 h27 h29 h7 h8 h35)))
  (fun h14 => avoid 6 3 5 0 8 1 7 (!k) (by decide) h24 h23 h5 h8 h15 h14 h34)))
  (fun h12 => avoid 6 3 5 1 8 0 7 (!k) (by decide) h24 h23 h12 h15 h8 h7 h34)))
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => avoid 6 3 5 1 7 0 8 (!k) (by decide) h24 h23 h12 h14 h7 h8 h35)))
  (fun h29 => avoid 6 3 5 0 8 4 7 (!k) (by decide) h24 h23 h5 h8 h30 h29 h34)))
  (fun h27 => avoid 6 3 5 4 8 0 7 (!k) (by decide) h24 h23 h27 h30 h8 h7 h34))))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h28 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31)))
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h13 => avoid 5 3 6 1 8 0 7 (!k) (by decide) h23 h24 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 3 6 0 8 1 7 (!k) (by decide) h23 h24 h6 h8 h15 h14 h32)))
  (fun h12 => avoid 6 3 5 1 8 0 7 (!k) (by decide) h24 h23 h12 h15 h8 h7 h34)))))
  (fun h21 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))
  (fun h13 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31)))))
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => avoid 6 0 8 4 5 2 7 (!k) (by decide) h6 h8 h30 h27 h18 h20 h34)))
  (fun h12 => avoid 6 0 8 1 5 2 7 (!k) (by decide) h6 h8 h15 h12 h18 h20 h34)))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))
  (fun h21 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 2 4 (by decide) h6 h19 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h29 => avoid 5 4 7 2 8 0 6 (!k) (by decide) h27 h29 h20 h21 h8 h6 h31)))
  (fun h12 => avoid 6 1 5 2 8 0 7 (!k) (by decide) h13 h12 h18 h21 h8 h7 h34))
  (fun h14 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => avoid 5 1 7 2 8 0 6 (!k) (by decide) h12 h14 h20 h21 h8 h6 h31)))
  (fun h13 => avoid 6 1 5 0 8 2 7 (!k) (by decide) h13 h12 h5 h8 h21 h20 h34))))
  (fun h27 => avoid 6 4 5 2 8 0 7 (!k) (by decide) h28 h27 h18 h21 h8 h7 h34))
  (fun h29 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))))
  (fun h23 => avoid 6 3 5 2 7 0 8 (!k) (by decide) h24 h23 h18 h20 h7 h8 h35)))))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h5 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h30 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h12 h13 h24 h25 h7 h8 h33))))
  (fun h28 => avoid 5 0 8 4 6 3 7 (!k) (by decide) h5 h8 h30 h28 h24 h25 h32)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h29 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h23 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 7 0 8 (!k) (by decide) h12 h13 h24 h25 h7 h8 h33)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))))
  (fun h18 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h21 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31)))
  (fun h27 => avoid 6 4 5 3 7 0 8 (!k) (by decide) h28 h27 h23 h25 h7 h8 h35))
  (fun h30 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31)))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))))
  (fun h26 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 2 3 4 0 1 7 k (by decide) h19 h16 h22 h4 h1 h14 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h18 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h23 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h23 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31))))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h13 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h12 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h28 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32))
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))))
  (fun h5 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h27 => avoid 5 4 6 0 8 3 7 (!k) (by decide) h27 h28 h6 h8 h26 h25 h32))
  (fun h30 => avoid 5 0 7 3 8 4 6 (!k) (by decide) h5 h7 h25 h26 h30 h28 h31))))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31)))
  (fun h12 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32))
  (fun h15 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))))
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31))
  (fun h21 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => avoid 5 1 6 3 8 0 7 (!k) (by decide) h12 h13 h24 h26 h8 h7 h32)))
  (fun h28 => avoid 5 0 8 3 6 4 7 (!k) (by decide) h5 h8 h26 h24 h28 h29 h32)))
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h28 => avoid 5 0 8 3 7 4 6 (!k) (by decide) h5 h8 h26 h25 h29 h28 h31)))
  (fun h21 => avoid 6 3 8 2 5 0 7 (!k) (by decide) h24 h26 h21 h18 h5 h7 h34))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h27 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h30 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))))
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h18 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h18 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32)))
  (fun h13 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))))
  (fun h20 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h5 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 2 (by decide) h6 h13 h19)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 2 4 (by decide) h13 h19 h28)
  (fun h28 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 2 5) k
  (fun h18 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h23 h24 h28 h30 h8 h7 h32)))
  (fun h21 => avoid 5 2 8 3 6 0 7 (!k) (by decide) h18 h21 h26 h24 h6 h7 h32)))
  (fun h27 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32)))
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 2 3 4 0 1 8 k (by decide) h18 h16 h22 h4 h1 h15 h33)
  (fun h33 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 3 7) k
  (fun h25 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h25 => avoid 5 4 6 0 7 3 8 (!k) (by decide) h27 h28 h6 h7 h25 h26 h33))
  (fun h32 => avoid 5 4 6 3 8 0 7 (!k) (by decide) h27 h28 h24 h26 h8 h7 h32))))
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))))
  (fun h13 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h20 => splitEdge (e 2 5) k
  (fun h18 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h18 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h32 => avoid 5 0 8 3 6 1 7 (!k) (by decide) h5 h8 h26 h24 h13 h14 h32))
  (fun h25 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31)))
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h12 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h19 => splitEdge (e 2 5) k
  (fun h18 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 3 (by decide) h5 h18 h23)
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 3 (by decide) h12 h18 h23)
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 2 3 4 (by decide) h18 h23 h27)
  (fun h27 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 2 3 4 0 1 6 k (by decide) h21 h16 h22 h4 h1 h13 h35)
  (fun h35 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 6 0 8 1 5 4 7 (!k) (by decide) h6 h8 h15 h12 h27 h29 h34))
  (fun h25 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31)))
  (fun h26 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h14 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h28 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h26 => avoid 6 4 5 0 8 3 7 (!k) (by decide) h28 h27 h5 h8 h26 h25 h34)))
  (fun h14 => avoid 6 4 5 1 7 0 8 (!k) (by decide) h28 h27 h12 h14 h7 h8 h35))
  (fun h15 => avoid 6 4 5 1 8 0 7 (!k) (by decide) h28 h27 h12 h15 h8 h7 h34)))))
  (fun h13 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => avoid 5 0 7 3 8 1 6 (!k) (by decide) h5 h7 h25 h26 h15 h13 h31)))
  (fun h29 => avoid 5 4 7 0 8 1 6 (!k) (by decide) h27 h29 h7 h8 h15 h13 h31)))
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 6 7) k
  (fun h34 => splitEdge (e 0 6) k
  (fun h6 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h6 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => avoid 5 1 6 0 8 4 7 (!k) (by decide) h12 h13 h6 h8 h30 h29 h32)))
  (fun h34 => avoid 6 1 5 4 8 0 7 (!k) (by decide) h13 h12 h27 h30 h8 h7 h34))
  (fun h14 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31)))))
  (fun h20 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h15 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31)))
  (fun h21 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 2 3 4 0 1 7 k (by decide) h18 h16 h22 h4 h1 h14 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 7) k
  (fun h25 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h25 => avoid 5 0 8 2 6 3 7 (!k) (by decide) h5 h8 h21 h19 h24 h25 h32)))
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h29 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31))
  (fun h14 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31))))))
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 3 4 0 1 2 5 k (by decide) h26 h22 h4 h1 h9 h18 h33)
  (fun h33 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h30 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h12 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => avoid 5 1 7 4 8 0 6 (!k) (by decide) h12 h14 h29 h30 h8 h6 h31))
  (fun h28 => avoid 5 1 7 0 8 4 6 (!k) (by decide) h12 h14 h7 h8 h30 h28 h31)))
  (fun h5 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 0 7 4 8 1 6 (!k) (by decide) h5 h7 h29 h30 h15 h13 h31))
  (fun h28 => avoid 5 0 7 1 8 4 6 (!k) (by decide) h5 h7 h14 h15 h30 h28 h31)))
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 3 6 4 8 0 7 (!k) (by decide) h23 h24 h28 h30 h8 h7 h32))
  (fun h13 => avoid 5 3 6 1 8 0 7 (!k) (by decide) h23 h24 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 3 6 0 8 1 7 (!k) (by decide) h23 h24 h6 h8 h15 h14 h32)))))
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))))
  (fun h25 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 2 7) k
  (fun h20 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h20 => avoid 5 3 7 2 6 0 8 (!k) (by decide) h23 h25 h20 h19 h6 h8 h33))
  (fun h29 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31))
  (fun h14 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31)))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))))
  (fun h21 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31)))
  (fun h12 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31)))
  (fun h20 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 0 7 2 8 1 6 (!k) (by decide) h5 h7 h20 h21 h15 h13 h31)))
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))))
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 0 5) k
  (fun h5 => r5 0 2 4 (by decide) h5 h18 h27)
  (fun h5 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31)))
  (fun h27 => avoid 5 4 6 0 8 2 7 (!k) (by decide) h27 h28 h6 h8 h21 h20 h32))))
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32))
  (fun h15 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))))
  (fun h24 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32)))
  (fun h25 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31))))
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 3 4 0 1 2 5 k (by decide) h25 h22 h4 h1 h9 h18 h32)
  (fun h32 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 2 8) k
  (fun h21 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h21 => avoid 5 3 8 2 6 0 7 (!k) (by decide) h23 h26 h21 h19 h6 h7 h32))
  (fun h30 => avoid 5 3 8 4 7 0 6 (!k) (by decide) h23 h26 h30 h29 h7 h6 h31))
  (fun h15 => avoid 5 3 8 1 7 0 6 (!k) (by decide) h23 h26 h15 h14 h7 h6 h31)))
  (fun h28 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h13 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))))
  (fun h25 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h27 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))
  (fun h30 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h29 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))))
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h15 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))
  (fun h14 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31)))))
  (fun h28 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 2 4 (by decide) h12 h18 h27)
  (fun h12 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => avoid 5 1 7 3 8 0 6 (!k) (by decide) h12 h14 h25 h26 h8 h6 h31))
  (fun h24 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31))))
  (fun h27 => avoid 6 4 5 3 8 0 7 (!k) (by decide) h28 h27 h23 h26 h8 h7 h34))
  (fun h29 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31))))
  (fun h13 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h29 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h30 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 1 2 3 4 0 6 k (by decide) h14 h9 h16 h22 h4 h6 h34)
  (fun h34 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 0 5) k
  (fun h5 => r5 0 1 2 (by decide) h5 h12 h18)
  (fun h5 => splitEdge (e 3 6) k
  (fun h24 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h24 => avoid 5 0 7 4 8 3 6 (!k) (by decide) h5 h7 h29 h30 h26 h24 h31)))
  (fun h12 => avoid 6 1 5 3 8 0 7 (!k) (by decide) h13 h12 h23 h26 h8 h7 h34)))
  (fun h6 => avoid 5 3 7 4 8 0 6 (!k) (by decide) h23 h25 h29 h30 h8 h6 h31)))
  (fun h28 => avoid 5 3 8 0 7 4 6 (!k) (by decide) h23 h26 h8 h7 h29 h28 h31)))
  (fun h14 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))
  (fun h15 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))
  (fun h21 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h20 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))))
  (fun h18 => splitEdge (e 2 8) k
  (fun h21 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 4 (by decide) h15 h21 h30)
  (fun h15 => splitEdge (e 3 8) k
  (fun h26 => r8 2 3 4 (by decide) h21 h26 h30)
  (fun h26 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h14 => splitEdge (e 4 7) k
  (fun h29 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h29 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 2 6 1 7 0 8 (!k) (by decide) h18 h19 h13 h14 h7 h8 h33))
  (fun h6 => avoid 5 2 6 0 7 1 8 (!k) (by decide) h18 h19 h6 h7 h14 h15 h33)))
  (fun h5 => avoid 6 2 5 0 8 1 7 (!k) (by decide) h19 h18 h5 h8 h15 h14 h34)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => avoid 5 4 7 0 8 3 6 (!k) (by decide) h27 h29 h7 h8 h26 h24 h31))
  (fun h12 => avoid 5 1 7 0 8 3 6 (!k) (by decide) h12 h14 h7 h8 h26 h24 h31))
  (fun h5 => avoid 5 0 7 1 8 3 6 (!k) (by decide) h5 h7 h14 h15 h26 h24 h31)))))
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 0 1 2 3 4 8 k (by decide) h5 h1 h9 h16 h22 h30 h33)
  (fun h33 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32)))
  (fun h12 => avoid 6 2 5 1 8 0 7 (!k) (by decide) h19 h18 h12 h15 h8 h7 h34))
  (fun h6 => avoid 5 2 6 0 7 3 8 (!k) (by decide) h18 h19 h6 h7 h25 h26 h33)))
  (fun h5 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h19 h18 h5 h8 h26 h25 h34)))
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 2 3 4 0 1 5 k (by decide) h20 h16 h22 h4 h1 h12 h32)
  (fun h32 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))
  (fun h12 => avoid 5 1 8 0 7 3 6 (!k) (by decide) h12 h15 h8 h7 h25 h24 h31))))
  (fun h20 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 8 2 3 4 0 1 5 k (by decide) h21 h16 h22 h4 h1 h12 h33)
  (fun h33 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 5 4 6 2 7 0 8 (!k) (by decide) h27 h28 h19 h20 h7 h8 h33))))
  (fun h23 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))
  (fun h24 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31)))))
  (fun h30 => splitEdge (e 2 7) k
  (fun h20 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => r7 1 2 4 (by decide) h14 h20 h29)
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h25 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h28 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))
  (fun h13 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 1 7 (!k) (by decide) h18 h19 h6 h8 h15 h14 h32)))
  (fun h23 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => avoid 5 3 7 1 8 0 6 (!k) (by decide) h23 h25 h14 h15 h8 h6 h31))
  (fun h28 => avoid 5 3 7 0 8 4 6 (!k) (by decide) h23 h25 h7 h8 h30 h28 h31))
  (fun h13 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31))))
  (fun h26 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h24 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 3 7 (!k) (by decide) h18 h19 h6 h8 h26 h25 h32)))
  (fun h5 => avoid 6 2 5 0 8 3 7 (!k) (by decide) h19 h18 h5 h8 h26 h25 h34)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h23 => avoid 5 3 8 0 7 1 6 (!k) (by decide) h23 h26 h8 h7 h14 h13 h31))
  (fun h5 => avoid 5 0 8 3 7 1 6 (!k) (by decide) h5 h8 h26 h25 h14 h13 h31))))))
  (fun h29 => splitEdge (e 1 7) k
  (fun h14 => splitEdge (e 3 7) k
  (fun h25 => r7 1 2 3 (by decide) h14 h20 h25)
  (fun h25 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 3 4 0 1 2 7 k (by decide) h24 h22 h4 h1 h9 h20 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h28 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))
  (fun h6 => avoid 5 2 6 0 8 4 7 (!k) (by decide) h18 h19 h6 h8 h30 h29 h32)))
  (fun h5 => avoid 6 2 5 0 8 4 7 (!k) (by decide) h19 h18 h5 h8 h30 h29 h34)))
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 1 2 3 4 0 5 k (by decide) h14 h9 h16 h22 h4 h5 h32)
  (fun h32 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => avoid 5 2 6 3 7 0 8 (!k) (by decide) h18 h19 h24 h25 h7 h8 h33))
  (fun h26 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32)))
  (fun h27 => avoid 5 4 8 0 7 3 6 (!k) (by decide) h27 h30 h8 h7 h25 h24 h31))
  (fun h5 => avoid 5 0 8 4 7 3 6 (!k) (by decide) h5 h8 h30 h29 h25 h24 h31))))
  (fun h14 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 2 3 4 0 1 6 k (by decide) h20 h16 h22 h4 h1 h13 h34)
  (fun h34 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 6 8) k
  (fun h35 => avoid 8 2 3 4 0 1 6 k (by decide) h21 h16 h22 h4 h1 h13 h35)
  (fun h35 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => avoid 6 2 5 1 7 0 8 (!k) (by decide) h19 h18 h12 h14 h7 h8 h35)))
  (fun h27 => avoid 6 2 5 4 8 0 7 (!k) (by decide) h19 h18 h27 h30 h8 h7 h34))
  (fun h5 => avoid 6 2 5 0 8 4 7 (!k) (by decide) h19 h18 h5 h8 h30 h29 h34)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 5 8) k
  (fun h33 => splitEdge (e 1 8) k
  (fun h15 => avoid 8 1 2 3 4 0 5 k (by decide) h15 h9 h16 h22 h4 h5 h33)
  (fun h15 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h23 => splitEdge (e 3 7) k
  (fun h25 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h25 => avoid 5 3 7 0 8 1 6 (!k) (by decide) h23 h25 h7 h8 h15 h13 h31)))
  (fun h32 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32)))
  (fun h33 => avoid 5 2 6 1 7 0 8 (!k) (by decide) h18 h19 h13 h14 h7 h8 h33))
  (fun h27 => avoid 5 4 8 0 7 1 6 (!k) (by decide) h27 h30 h8 h7 h14 h13 h31))
  (fun h5 => avoid 5 0 8 4 7 1 6 (!k) (by decide) h5 h8 h30 h29 h14 h13 h31)))))
  (fun h20 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 8) k
  (fun h15 => r8 1 2 3 (by decide) h15 h21 h26)
  (fun h15 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => avoid 5 3 6 2 7 0 8 (!k) (by decide) h23 h24 h19 h20 h7 h8 h33)))
  (fun h12 => avoid 5 1 8 0 7 2 6 (!k) (by decide) h12 h15 h8 h7 h20 h19 h31))
  (fun h13 => avoid 5 2 7 0 8 1 6 (!k) (by decide) h18 h20 h7 h8 h15 h13 h31))))
  (fun h26 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 3 4 0 1 2 8 k (by decide) h23 h22 h4 h1 h9 h21 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => avoid 5 1 6 2 7 0 8 (!k) (by decide) h12 h13 h19 h20 h7 h8 h33))))
  (fun h23 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31))
  (fun h24 => avoid 5 2 7 0 8 3 6 (!k) (by decide) h18 h20 h7 h8 h26 h24 h31)))
  (fun h27 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31))
  (fun h28 => avoid 5 2 7 0 8 4 6 (!k) (by decide) h18 h20 h7 h8 h30 h28 h31))))
  (fun h21 => splitEdge (e 4 7) k
  (fun h29 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 1 7) k
  (fun h14 => r7 1 3 4 (by decide) h14 h25 h29)
  (fun h14 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 2 7) k
  (fun h20 => r7 2 3 4 (by decide) h20 h25 h29)
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 0 1 2 3 4 7 k (by decide) h5 h1 h9 h16 h22 h29 h32)
  (fun h32 => splitEdge (e 3 5) k
  (fun h23 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 4 5) k
  (fun h27 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32)))
  (fun h24 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32))))
  (fun h5 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 5 3 8 0 7 2 6 (!k) (by decide) h23 h26 h8 h7 h20 h19 h31)))
  (fun h27 => avoid 6 4 5 0 8 2 7 (!k) (by decide) h28 h27 h5 h8 h21 h20 h34))
  (fun h30 => avoid 5 0 7 2 8 4 6 (!k) (by decide) h5 h7 h20 h21 h30 h28 h31))))
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 7 8) k
  (fun h36 => avoid 7 4 0 1 2 3 8 k (by decide) h29 h4 h1 h9 h16 h26 h36)
  (fun h36 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 5 4 8 0 7 2 6 (!k) (by decide) h27 h30 h8 h7 h20 h19 h31)))
  (fun h23 => avoid 7 0 5 3 6 2 8 (!k) (by decide) h7 h5 h23 h24 h19 h21 h36)))
  (fun h26 => avoid 5 0 7 2 8 3 6 (!k) (by decide) h5 h7 h20 h21 h26 h24 h31)))
  (fun h15 => avoid 5 0 7 1 8 2 6 (!k) (by decide) h5 h7 h14 h15 h21 h19 h31))))
  (fun h13 => avoid 5 2 8 0 7 1 6 (!k) (by decide) h18 h21 h8 h7 h14 h13 h31))
  (fun h12 => avoid 5 1 7 0 8 2 6 (!k) (by decide) h12 h14 h7 h8 h21 h19 h31)))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 5 7) k
  (fun h32 => avoid 7 4 0 1 2 3 5 k (by decide) h29 h4 h1 h9 h16 h23 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 7 4 0 1 2 3 6 k (by decide) h29 h4 h1 h9 h16 h24 h34)
  (fun h34 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h6 => splitEdge (e 4 6) k
  (fun h28 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h28 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h12 h15 h21 h19 h6 h7 h32)))
  (fun h27 => avoid 5 4 6 2 8 0 7 (!k) (by decide) h27 h28 h19 h21 h8 h7 h32))
  (fun h30 => avoid 5 2 6 4 8 0 7 (!k) (by decide) h18 h19 h28 h30 h8 h7 h32))))
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 4 5) k
  (fun h27 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h27 => splitEdge (e 4 8) k
  (fun h30 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h30 => avoid 6 2 5 4 8 0 7 (!k) (by decide) h19 h18 h27 h30 h8 h7 h34)))
  (fun h15 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h12 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 3 (by decide) h5 h12 h23)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 3 (by decide) h6 h13 h24)
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h6 => avoid 5 2 8 3 7 0 6 (!k) (by decide) h18 h21 h26 h25 h7 h6 h31))
  (fun h5 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31)))))
  (fun h24 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31))
  (fun h23 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h29 => splitEdge (e 4 5) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h28 => splitEdge (e 3 7) k
  (fun h25 => splitEdge (e 5 7) k
  (fun h32 => avoid 5 4 0 1 2 3 7 k (by decide) h27 h4 h1 h9 h16 h25 h32)
  (fun h32 => splitEdge (e 6 7) k
  (fun h34 => avoid 6 4 0 1 2 3 7 k (by decide) h28 h4 h1 h9 h16 h25 h34)
  (fun h34 => splitEdge (e 4 8) k
  (fun h30 => splitEdge (e 1 6) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h6 => splitEdge (e 3 6) k
  (fun h24 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h24 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h15 => avoid 5 1 8 2 6 0 7 (!k) (by decide) h12 h15 h21 h19 h6 h7 h32)))
  (fun h23 => avoid 5 3 6 2 8 0 7 (!k) (by decide) h23 h24 h19 h21 h8 h7 h32))
  (fun h26 => avoid 5 2 6 3 8 0 7 (!k) (by decide) h18 h19 h24 h26 h8 h7 h32))))
  (fun h13 => splitEdge (e 1 5) k
  (fun h12 => splitEdge (e 1 8) k
  (fun h15 => splitEdge (e 3 5) k
  (fun h23 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h23 => splitEdge (e 3 8) k
  (fun h26 => r8 1 3 4 (by decide) h15 h26 h30)
  (fun h26 => avoid 6 2 5 3 8 0 7 (!k) (by decide) h19 h18 h23 h26 h8 h7 h34)))
  (fun h15 => avoid 5 2 6 1 8 0 7 (!k) (by decide) h18 h19 h13 h15 h8 h7 h32))
  (fun h12 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h30 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 5) k
  (fun h12 => r5 0 1 4 (by decide) h5 h12 h27)
  (fun h12 => splitEdge (e 1 6) k
  (fun h13 => r6 0 1 4 (by decide) h6 h13 h28)
  (fun h13 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32)))
  (fun h6 => avoid 5 2 8 4 7 0 6 (!k) (by decide) h18 h21 h30 h29 h7 h6 h31))
  (fun h5 => avoid 5 0 7 4 8 2 6 (!k) (by decide) h5 h7 h29 h30 h21 h19 h31)))))
  (fun h25 => splitEdge (e 3 5) k
  (fun h23 => splitEdge (e 3 6) k
  (fun h24 => splitEdge (e 0 5) k
  (fun h5 => r5 0 3 4 (by decide) h5 h23 h27)
  (fun h5 => splitEdge (e 3 8) k
  (fun h26 => splitEdge (e 5 8) k
  (fun h33 => avoid 5 4 0 1 2 3 8 k (by decide) h27 h4 h1 h9 h16 h26 h33)
  (fun h33 => splitEdge (e 1 5) k
  (fun h12 => r5 1 3 4 (by decide) h12 h23 h27)
  (fun h12 => splitEdge (e 0 6) k
  (fun h6 => r6 0 3 4 (by decide) h6 h24 h28)
  (fun h6 => splitEdge (e 1 6) k
  (fun h13 => r6 1 3 4 (by decide) h13 h24 h28)
  (fun h13 => splitEdge (e 5 7) k
  (fun h32 => splitEdge (e 2 7) k
  (fun h20 => avoid 5 3 4 0 1 2 7 k (by decide) h23 h22 h4 h1 h9 h20 h32)
  (fun h20 => avoid 5 1 6 0 7 2 8 (!k) (by decide) h12 h13 h6 h7 h20 h21 h33))
  (fun h32 => avoid 5 1 6 2 8 0 7 (!k) (by decide) h12 h13 h19 h21 h8 h7 h32))))))
  (fun h26 => avoid 5 0 7 3 8 2 6 (!k) (by decide) h5 h7 h25 h26 h21 h19 h31)))
  (fun h24 => avoid 5 2 8 0 7 3 6 (!k) (by decide) h18 h21 h8 h7 h25 h24 h31))
  (fun h23 => avoid 5 3 7 0 8 2 6 (!k) (by decide) h23 h25 h7 h8 h21 h19 h31)))
  (fun h28 => avoid 5 2 8 0 7 4 6 (!k) (by decide) h18 h21 h8 h7 h29 h28 h31))
  (fun h27 => avoid 5 4 7 0 8 2 6 (!k) (by decide) h27 h29 h7 h8 h21 h19 h31)))))))

open Finset
abbrev V := Fin 13
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) : False := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 8 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 8 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ #L by omega)
  let p : Fin 7 → V := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ h =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext h)
  have pm (i : Fin 7) : p i ∈ L := sub ((T.equivFinOfCardEq sz).symm i).property
  exact safe p k pi fun i => clique _ (pm i) _ (pm _) (fun e =>
    next_ne_self (by decide : 2 ≤ 7) i (pi e).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bool_seven (e : E) (sym : ∀ x y, e x y = e y x) :
    ∃ (f : Fin 7 → V) (k : Bool), Function.Injective f ∧
      ∀ i, e (f i) (f (next i)) = k := by
  apply Classical.byContradiction
  intro hn
  have safe : Safe e := fun p k h h' => hn ⟨p,k,h,h'⟩
  let j := fun a : Fin 9 => Fin.castAdd 4 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 13) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem side {m : ℕ} (c : Coloring m) (r : Color) (p : V → Vertex m)
    (inj : Function.Injective p) (miss : ∀ i j, i ≠ j → c.color (p i) (p j) ≠ r) :
    HasMonoCycle c 7 := by
  let e : E := fun i j => Five.bit r (c.color (p i) (p j))
  obtain ⟨f,k,fi,h⟩ := bool_seven e (fun x y => congrArg (Five.bit r) (c.symmetric _ _))
  have ne (i : Fin 7) : f i ≠ f (next i) := fun eq =>
    next_ne_self (by decide : 2 ≤ 7) i (fi eq).symm
  refine ⟨p ∘ f,c.color (p (f 0)) (p (f (next 0))),fun _ _ eq => fi (inj eq),?_⟩
  intro i
  exact Five.bit_inj r _ _ (miss _ _ (ne i)) (miss _ _ (ne 0)) ((h i).trans (h 0).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bipartiteColour (c : Coloring 25) (r : Color)
    (hB : Core.Bip c r (fun _ => true)) : HasMonoCycle c 7 := by
  obtain ⟨cut,hcut⟩ := hB
  let S := fun b : Bool => (univ : Finset (Vertex 25)).filter fun x => cut x = b
  have htotal : #(S false) + #(S true) = 25 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun x => cut x = false)
    simpa [S] using h
  have hlarge : ∃ b, 13 ≤ #(S b) := by
    by_cases hb : 13 ≤ #(S false)
    · exact ⟨false,hb⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩ := hlarge
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq hb
  let p : V → Vertex 25 := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ e =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext e)
  have pm (i : V) : cut (p i) = b :=
    (mem_filter.mp (hT ((T.equivFinOfCardEq sz).symm i).property)).2
  refine side c r p pi ?_
  intro i j ne col
  exact hcut _ _ (fun e => ne (pi e)) rfl rfl col ((pm i).trans (pm j).symm)

end Erdos556.Seven
end

-- SevenFinish
section
namespace Erdos556.Seven.Critical
open Finset
abbrev V := Fin 12
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 6 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 7 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 7 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 6 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 6 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 3 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 12) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Critical

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Missing (c : Coloring m) (r : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ r

def Full (c : Coloring m) (k : Color) (D : Finset (Vertex m)) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → c.color a b = k

def Rich (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  #(D.filter (fun y => c.color x y ≠ k)) ≤ 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_block (miss : Missing c r A) (n : #A = 12) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 12 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 12) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 12) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Critical.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Critical.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Critical.six_set e
    (fun i j => congrArg (Five.bit r) (c.symmetric _ _)) sf
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #T by omega)
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ fi,sz],_,mi _ _ ab,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm i
  intro x hx y hy xy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := fun eq => xy (congrArg f eq)
  exact Five.bit_inj r _ _ (mi i j ne) (mi a b ab)
    ((co i hi j hj ne).trans (co a ha b hb ab).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycle {x y z u v w a : Vertex m} (nd : [x,y,z,u,v,w,a].Nodup)
    (xy : c.color x y = k) (yz : c.color y z = k) (zu : c.color z u = k)
    (uv : c.color u v = k) (vw : c.color v w = k) (wa : c.color w a = k)
    (ax : c.color a x = k) : HasMonoCycle c 7 := by
  let f : Fin 7 → Vertex m := [x,y,z,u,v,w,a].get
  refine ⟨f,k,fun _ _ h => nd.get_inj_iff.mp h,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zu,uv,vw,wa,ax,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem scarce (full : Full c k D) (sz : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    {x : Vertex m} (nx : x ∉ D) :
    #(D.filter (fun y => c.color x y = k)) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  by_contra ab
  have db' : b ∈ D.erase a := mem_erase.mpr ⟨Ne.symm ab,db⟩
  have rem : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem db',card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rem
  have dm : p ∈ D ∧ q ∈ D ∧ u ∈ D ∧ v ∈ D ∧ p ≠ a ∧ v ≠ b := by
    have h : ∀ z ∈ ({p,q,u,v} : Finset (Vertex m)), z ≠ b ∧ z ≠ a ∧ z ∈ D := by
      rw [← eq];simp
    exact ⟨(h p (by simp)).2.2,(h q (by simp)).2.2,(h u (by simp)).2.2,
      (h v (by simp)).2.2,(h p (by simp)).2.1,(h v (by simp)).1⟩
  obtain ⟨dp,dq,du,dv,pa,vb⟩ := dm
  have hn : a ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  have hm : b ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  apply avoid
  apply cycle _ xa (full _ da _ dp pa.symm) (full _ dp _ dq pq)
    (full _ dq _ du qu) (full _ du _ dv uv) (full _ dv _ db vb)
    ((c.symmetric b x).trans xb)
  simp at hn hm ⊢; grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem rich_common (size : #D = 6) {x y : Vertex m} (hx : Rich c k D x)
    (hy : Rich c k D y) (a b d : Vertex m) :
    ∃ z ∈ D, c.color x z = k ∧ c.color y z = k ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
  let B := D.filter fun t => c.color x t ≠ k
  let F := D.filter fun t => c.color y t ≠ k
  have h : #(insert a (insert b (insert d (B ∪ F)))) < #D := by
    have h := card_union_le B F
    have := card_insert_le d (B ∪ F)
    have := card_insert_le b (insert d (B ∪ F))
    have := card_insert_le a (insert b (insert d (B ∪ F)))
    change #B ≤ 1 at hx
    change #F ≤ 1 at hy
    omega
  obtain ⟨z,hz,nh⟩ := exists_mem_notMem_of_card_lt_card h
  simp [B,F,hz] at nh
  exact ⟨z,hz,by grind⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem rich_miss (size : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (rich : ∀ x ∈ W, Rich c k D x) :
    Missing c k W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  obtain ⟨p,hp,yp,up,_,_,_⟩ := rich_common size (rich _ hy) (rich _ hu.2.2) x y u
  obtain ⟨q,hq,uq,vq,qp,_,_⟩ := rich_common size (rich _ hu.2.2) (rich _ hv.2.2) p y x
  obtain ⟨r,hr,vr,xr,rp,rq,_⟩ := rich_common size (rich _ hv.2.2) (rich _ hx) p q x
  have pw := disjoint_left.mp sep hp
  have qw := disjoint_left.mp sep hq
  have rw' := disjoint_left.mp sep hr
  apply avoid
  apply cycle _ col yp ((c.symmetric p u).trans up) uq ((c.symmetric q v).trans vq)
    vr ((c.symmetric r x).trans xr)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_bridge (size : #D = 6) (sw : #W = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ x ∈ W, Rich c k D x) (opp : ∀ x ∈ D, Rich c k W x)
    {x : Vertex m} (xd : x ∉ D) (xw : x ∉ W) :
    (∀ d ∈ D, c.color x d ≠ k) ∨ (∀ w ∈ W, c.color x w ≠ k) := by
  by_contra! both
  obtain ⟨⟨d,hd,xdc⟩,w,hw,xwc⟩ := both
  obtain ⟨u,hu,du,_,uw,_,_⟩ := rich_common sw (opp _ hd) (opp _ hd) w x d
  obtain ⟨t,ht,_,_,tu,tw,_⟩ := rich_common sw (opp _ hd) (opp _ hd) u w x
  obtain ⟨v,hv,uv,tv,vd,_,_⟩ := rich_common size (rich _ hu) (rich _ ht) d x u
  obtain ⟨s,hs,ts,ws,sd,sv,_⟩ := rich_common size (rich _ ht) (rich _ hw) d v x
  have dv := disjoint_left.mp sep hd
  have vv := disjoint_left.mp sep hv
  have ss := disjoint_left.mp sep hs
  apply avoid
  apply cycle _ xdc du uv ((c.symmetric v t).trans tv) ts ((c.symmetric s w).trans ws)
    ((c.symmetric w x).trans xwc)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem critical_twelve (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #((A \ D)) = 6 ∧ ∃ k : Color, k ≠ r ∧
      Full c k D ∧ Full c k (A \ D) ∧
      ∀ x ∉ A, Rich c r D x ∨ Rich c r (A \ D) x := by
  obtain ⟨D,sub,sz,k,kr,full⟩ := six_block miss n avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  let W := A \ D
  have sw : #W = 6 := by simp [W,card_sdiff_of_subset sub,sz,n]
  have sep : Disjoint D W := disjoint_sdiff
  have ws : W ⊆ A := sdiff_subset
  have rich (x : Vertex m) (hx : x ∈ W) : Rich c t D x := by
    have nx := (mem_sdiff.mp hx).2
    apply le_trans _ (scarce full sz avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (ws hx) _ (sub hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  have fw : Full c k W := by
    have mt := rich_miss sz avoid sep (by omega) rich
    intro x hx y hy xy
    rcases tri (c.color x y) with e|e|e
    · exact False.elim (miss _ (ws hx) _ (ws hy) xy e)
    · exact e
    · exact False.elim (mt x hx y hy xy e)
  have opp (x : Vertex m) (hx : x ∈ D) : Rich c t W x := by
    have nx : x ∉ W := disjoint_left.mp sep hx
    apply le_trans _ (scarce fw sw avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (sub hx) _ (ws hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  refine ⟨D,sub,sz,sw,k,kr,full,fw,?_⟩
  intro x nx
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (fb : Full c k B)
      (mn : ∀ b ∈ B, c.color x b ≠ t) : Rich c r B x := by
    apply le_trans _ (scarce fb nb avoid (x:=x) (fun h => nx (bs h)))
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,(or_iff_left (mn _ hy)).mp ((or_iff_right hc).mp (tri _))⟩
  rcases no_bridge sz sw avoid sep rich opp (x:=x) (fun h => nx (sub h))
      (fun h => nx (ws h)) with h|h
  · exact Or.inl (aux sub sz full h)
  · exact Or.inr (aux ws sw fw h)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_contacts (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) (x : Vertex m) (nx : x ∉ A) :
    5 ≤ #(A.filter (fun y => c.color x y = r)) := by
  obtain ⟨D,sub,sz,sw,_,_,_,_,h⟩ := critical_twelve miss n avoid
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (rb : Rich c r B x) :
      5 ≤ #(A.filter (fun y => c.color x y = r)) := by
    have eq := card_filter_add_card_filter_not (s:=B) (fun y => c.color x y = r)
    have sm := card_le_card (filter_subset_filter (fun y => c.color x y = r) bs)
    simp only [Rich,ne_eq] at rb
    omega
  rcases h x nx with a|a
  · exact aux sub sz a
  · exact aux sdiff_subset sw a

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A B D W X Y : Finset (Vertex m)} {r : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem missing_bound (avoid : ¬HasMonoCycle c 7) (miss : Missing c r A) : #A ≤ 12 := by
  by_contra! h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 13 ≤ #A by omega)
  let p : Fin 13 → Vertex m := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ eq =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext eq)
  have pm (i : Fin 13) : p i ∈ A := sub ((T.equivFinOfCardEq sz).symm i).property
  exact avoid (side c r p pi (fun i j ne => miss _ (pm i) _ (pm j) (fun e => ne (pi e))))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.sub (h : Missing c r A) (s : B ⊆ A) : Missing c r B :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.join (a : Missing c r A) (b : Missing c r B)
    (ab : ∀ x ∈ A, ∀ y ∈ B, c.color x y ≠ r) : Missing c r (A ∪ B) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a _ hx _ hy xy
  · exact ab _ hx _ hy
  · rw [c.symmetric];exact ab _ hy _ hx
  · exact b _ hx _ hy xy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.add (a : Missing c r A) {x : Vertex m} (ab : ∀ y ∈ A, c.color x y ≠ r) :
    Missing c r (insert x A) := by
  have e : Missing c r {x} := by simp [Missing]
  simpa using e.join a (by simpa using ab)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Rich.many {x : Vertex m} (hr : Rich c r D x) (sz : #D = 6) :
    5 ≤ #(D.filter (fun y => c.color x y = r)) := by
  have eq := card_filter_add_card_filter_not (s:=D) (fun y => c.color x y = r)
  simp only [Rich,ne_eq] at hr
  omega

structure Split (c : Coloring m) (r : Color) (D W X Y : Finset (Vertex m)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  mis : Missing c r (D ∪ W)
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : Split c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,by rw [union_comm];exact s.mis,s.yw,s.xd⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hv.2.2) x u y
  obtain ⟨q,hq,vq,xq,qp,_,_⟩ := rich_common s.sd (s.xd _ hv.2.2) (s.xd _ hx) p x u
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  have := disjoint_left.mp s.dx hp
  have := disjoint_left.mp s.dx hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hz.2.2) w x y
    obtain ⟨q,hq,zq,vq,qp,qw,_⟩ := rich_common s.sw (s.yw _ hz.2.2) (s.yw _ hv) p w y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) w x y
    obtain ⟨q,hq,uq,xq,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) w x y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.dx hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {B D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem support {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 3 ≤ #Y) :
    ∃ T ⊆ W, 5 ≤ #T ∧ Missing c r (X ∪ T) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  refine ⟨W.filter (fun w => c.color v w = r),filter_subset ..,(s.yw _ hv).many s.sw,?_⟩
  apply (rich_miss s.sd avoid s.dx sx s.xd).join
    (s.mis.sub ((filter_subset ..).trans subset_union_right))
  intro u hu w hw
  exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem leftover {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 3 ≤ #X) (sy : 3 ≤ #Y)
    (bs : B ⊆ D ∪ W) (size : 12 ≤ #(X ∪ B)) (mi : Missing c r (X ∪ B))
    {w : Vertex m} (hw : w ∈ W) (wb : w ∉ B) : ∀ v ∈ Y, c.color v w ≠ r := by
  have eq := missing_bound avoid mi
  have nw : w ∉ X ∪ B := by simp [disjoint_left.mp s.wx hw,wb]
  have t := twelve_contacts mi (by omega) avoid w nw
  obtain ⟨u,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset (Vertex m)) < #((X ∪ B).filter (fun u => c.color w u = r)) by
      rw [card_singleton];omega)
  obtain ⟨mem,ux⟩ := hu
  obtain ⟨mem,wu⟩ := mem_filter.mp mem
  have ux : u ≠ x := by simpa using ux
  have xu : u ∈ X := (mem_union.mp mem).elim id (fun ub => False.elim
    (s.mis _ (mem_union_right _ hw) _ (bs ub) (fun e => wb (e.symm ▸ ub)) wu))
  have uw := (c.symmetric u w).trans wu
  intro v hv vw
  by_cases vy : v = y
  · subst v;exact s.no_self avoid hx xu hy hw ux col vw sx uw
  · exact s.no_other avoid hx xu hy hv hw vy col vw sy uw
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have small : #X ≤ 8 := by
    let T := W.filter fun w => c.color y w = r
    have tm : T ⊆ W := filter_subset ..
    have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
    have mm : Missing c r (X.erase x ∪ T) := by
      apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
        (s.mis.sub (tm.trans subset_union_right))
      intro u hu w hw
      exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
        (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
    have b := missing_bound avoid mm
    rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) tm),
      card_erase_of_mem hx] at b
    omega
  obtain ⟨T,ts,tn,mi⟩ := s.support avoid hx hy col (by omega) (by omega)
  have b := missing_bound avoid mi
  have e := card_union_of_disjoint (s.wx.symm.mono_right ts)
  have sw := s.sw
  obtain ⟨w,hw,wt⟩ := exists_mem_notMem_of_card_lt_card (show #T < #W by omega)
  have wm := s.leftover avoid hx hy col (by omega) (by omega)
    (ts.trans subset_union_right) (by omega) mi hw wt
  obtain ⟨U,us,un,mj⟩ := s.swap.support avoid hy hx ((c.symmetric _ _).trans col)
    (by omega) (by omega)
  have wu := disjoint_left.mp s.dw.symm hw
  have mm : Missing c r (Y ∪ insert w U) := by
    rw [union_insert]
    apply mj.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact wm z hz
    · exact s.mis _ (mem_union_right _ hw) _ (mem_union_left _ (us hz))
        (fun eq => wu (eq.symm ▸ us hz))
  have h : #(Y ∪ insert w U) = #Y + (#U + 1) := by
    rw [union_insert,card_insert_of_notMem,card_union_of_disjoint (s.dy.symm.mono_right us)]
    · omega
    · simp [disjoint_left.mp s.wy hw,show w ∉ U from fun h => wu (us h)]
  have bh := missing_bound avoid mm
  have sd := s.sd
  obtain ⟨d,hd,du⟩ := exists_mem_notMem_of_card_lt_card (show #U < #D by omega)
  have dm := s.swap.leftover avoid hy hx ((c.symmetric _ _).trans col) (by omega) (by omega)
    (insert_subset (mem_union_left _ hw) (us.trans subset_union_right))
    (by omega) mm hd (by simp [show d ≠ w from fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ hw),du])
  have md : Missing c r (insert d (X ∪ T)) := by
    apply mi.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact dm z hz
    · exact s.mis _ (mem_union_left _ hd) _ (mem_union_right _ (ts hz))
        (fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ ts hz))
  have f := missing_bound avoid md
  rw [card_insert_of_notMem] at f
  · omega
  · simp [disjoint_left.mp s.dx hd,show d ∉ T from fun h => disjoint_left.mp s.dw hd (ts h)]

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 10 ≤ #X) {y : Vertex m} (hy : y ∈ Y) (a b : Vertex m) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := W.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (s.mis.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := missing_bound avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub)] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (total : #X + #Y = 13) : False := by
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact rich_miss s.sw avoid s.wy sy s.yw
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) x y z
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.wy hw
    have := disjoint_left.mp s.wy hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.dx hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := missing_bound avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end Split
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_twelve {c : Coloring 25} {A : Finset (Vertex 25)} (avoid : ¬HasMonoCycle c 7)
    (miss : Missing c r A) : #A ≤ 11 := by
  have bd := missing_bound avoid miss
  by_contra! h
  obtain ⟨D,sub,sd,sw,_,_,_,_,rich⟩ := critical_twelve miss (by omega) avoid
  let W := A \ D
  let U := univ \ A
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    rw [show U = univ \ A from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 13
    omega
  have total : #X + #Y = 13 := by
    rw [show Y = U \ X from rfl,card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (sub hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  have s : Split c r D W X Y := by
    refine ⟨sd,sw,disjoint_sdiff,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,
      miss.sub (union_subset sub sdiff_subset),fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)

end Erdos556.Seven
end

-- SevenEleven
section
namespace Erdos556.Seven.Eleven
open Finset
abbrev V := Fin 11
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem hh (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h36 : e 5 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31))))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h13 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cw (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (_r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = k)
    (h13 : e 1 5 = k)
    (h20 : e 2 5 = k)
    : False :=
  splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr0 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = (!k))
    (h6 : e 0 6 = k)
    : False :=
  splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26)))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr1 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h13 : e 1 5 = (!k))
    (h14 : e 1 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tr2 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h20 : e 2 5 = (!k))
    (h21 : e 2 6 = k)
    : False :=
  splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 5) k
  (fun h5 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h14 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h32 => r6 0 1 4 (by decide) h6 h14 h32))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h5 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h5 => r5 0 1 2 (by decide) h5 h13 h20))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 5 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 6 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 6 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  by_cases many : 4 ≤ #H
  · have pair (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) (xy : x ≠ y) :
        e x y = (!k) ∧ (∃ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k)) ∧
        ∀ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k) → e (f i) y = (!k) := by
      obtain ⟨z,_,w,_,t,_,nd,s⟩ := three U (Subset.refl _) (by omega) x y
        (mem_filter.mp hx).1 (mem_filter.mp hy).1 xy
      let o := fun i j => e (g x y z w t i) (g x y z w t j)
      have no := ok x y z w t s nd
      have r5 : ban (row o 5) (!k) := by unfold o;rw [roweq _ _ _ _ _ x _ rfl];exact hhigh _ hx
      have r6 : ban (row o 6) (!k) := by unfold o;rw [roweq _ _ _ _ _ y _ rfl];exact hhigh _ hy
      have alt (a : Bool) : a ≠ (!k) → a = k := by cases a <;> cases k <;> decide
      refine ⟨?_,?_,?_⟩
      · by_contra h
        exact hh o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ h)
      · by_contra! h
        exact cw o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ (h 0 (by simp)))
          (alt _ (h 1 (by simp))) (alt _ (h 2 (by simp)))
      intro i hi b
      by_contra h
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact tr0 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr1 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr2 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #H by omega)
    obtain ⟨i,hi,xi⟩ := (pair x hx y hy xy).2.1
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq many
    have notin : f i ∉ T := fun h => (mem_sdiff.mp (mem_filter.mp (sub h)).1).2
      (mem_image_of_mem f (mem_univ i))
    have blue (u : V) (hu : u ∈ T) : e (f i) u = (!k) := by
      by_cases ne : x = u
      · rw [← ne];exact xi
      · exact (pair _ hx _ (sub hu) ne).2.2 i hi xi
    refine ⟨insert (f i) T,by rw [card_insert_of_notMem notin,sz],!k,?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact False.elim (ne rfl)
    · exact blue _ hv
    · rw [sym];exact blue _ hu
    · exact (pair _ (sub hu) _ (sub hv) ne).1
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 5 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 5 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 2 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 11) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Eleven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_block (miss : Missing c r A) (n : #A = 11) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 5 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 11 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 11) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 11) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Eleven.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Eleven.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Eleven.five_set e
    (fun i j => congrArg (Five.bit r) (c.symmetric _ _)) sf
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #T by omega)
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ fi,sz],_,mi _ _ ab,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm i
  intro x hx y hy xy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := fun eq => xy (congrArg f eq)
  exact Five.bit_inj r _ _ (mi i j ne) (mi a b ab)
    ((co i hi j hj ne).trans (co a ha b hb ab).symm)

def touch (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  D.filter fun z => c.color x z = k
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem touch_pair (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : 2 ≤ #(touch c k D x)) (ay : 2 ≤ #(touch c k D y)) :
    touch c k D y ⊆ touch c k D x ∧ #(touch c k D y) ≤ 2 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp ax
  have ja := (mem_filter.mp ha).1
  have jb := (mem_filter.mp hb).1
  have xa := (mem_filter.mp ha).2
  have xb := (mem_filter.mp hb).2
  have sub : touch c k D y ⊆ {a,b} := by
    intro z hz
    obtain ⟨dz,yz⟩ := mem_filter.mp hz
    by_contra out
    simp at out
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #((touch c k D y).erase z) by
      rw [card_erase_of_mem hz];omega)
    obtain ⟨wz,hw⟩ := mem_erase.mp hw
    obtain ⟨dw,yw⟩ := mem_filter.mp hw
    have rest : #(((D.erase a).erase b).erase z) = 2 := by
      rw [card_erase_of_mem (show z ∈ (D.erase a).erase b by simp [dz,out]),
          card_erase_of_mem (show b ∈ D.erase a by simp [jb,ab.symm]),card_erase_of_mem ja,n]
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(((D.erase a).erase b).erase z) by omega)
    simp only [mem_erase] at hu hv
    have du := hu.2.2.2
    have dv := hv.2.2.2
    apply avoid
    by_cases wa : w = a
    · subst w
      apply cycle _ xb (f _ jb _ du hu.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric a x).trans xa)
      simp;grind (splits := 60)
    by_cases wb : w = b
    · subst w
      apply cycle _ xa (f _ ja _ du hu.2.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric b x).trans xb)
      simp;grind (splits := 60)
    obtain ⟨q,hq,qw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex m)) < #(((D.erase a).erase b).erase z) by simp [rest])
    simp only [mem_erase] at hq
    simp at qw
    have dq := hq.2.2.2
    apply cycle _ xa (f _ ja _ dz (Ne.symm out.1)) ((c.symmetric z y).trans yz) yw
      (f _ dw _ dq (Ne.symm qw)) (f _ dq _ jb hq.2.1) ((c.symmetric b x).trans xb)
    simp;grind (splits := 60)
  exact ⟨sub.trans (by intro z hz;rcases mem_insert.mp hz with rfl|h;exact ha;simpa [mem_singleton.mp h] using hb),(card_le_card sub).trans (by simp [ab])⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem common_three (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : #(touch c k D x) ≤ 2) (ay : #(touch c k D y) ≤ 2) :
    #(touch c k D x ∪ touch c k D y) ≤ 3 ∧
    ((#(touch c k D x) ≤ 1 ↔ #(touch c k D y) ≤ 1) →
      #(touch c k D x ∪ touch c k D y) ≤ 2) := by
  have cap := card_union_le (touch c k D x) (touch c k D y)
  by_cases a : 2 ≤ #(touch c k D x)
  · by_cases b : 2 ≤ #(touch c k D y)
    · rw [union_eq_left.mpr (touch_pair f n avoid nx ny xy a b).1]
      omega
    · omega
  · omega

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pick {P Q R : Finset (Vertex m)} (sp : 2 ≤ #P) (sq : 2 ≤ #Q)
    (sr : 3 ≤ #R) : ∃ a ∈ P, ∃ b ∈ Q, ∃ d ∈ R, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #P by omega)
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a} : Finset (Vertex m)) < #Q by rw [card_singleton];omega)
  simp at ba
  obtain ⟨d,hd,dd⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,b} : Finset (Vertex m)) < #R by simp [Ne.symm ba];omega)
  simp at dd
  exact ⟨a,ha,b,hb,d,hd,Ne.symm ba,Ne.symm dd.1,Ne.symm dd.2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem moderate_miss (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (modest : ∀ x ∈ W, #(touch c k D x) ≤ 2)
    (two : ∀ x ∈ W, ∀ z ∈ D, c.color x z = k ∨ c.color x z = t) :
    Missing c t W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  let L := fun x => #(touch c k D x) ≤ 1
  let P := fun x y => D \ (touch c k D x ∪ touch c k D y)
  have good {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b) :
      2 ≤ #(P a b) ∧ ((L a ↔ L b) → 3 ≤ #(P a b)) := by
    have g := common_three f n avoid (disjoint_left.mp sep.symm ha)
      (disjoint_left.mp sep.symm hb) ab (modest _ ha) (modest _ hb)
    unfold P L
    have sub : touch c k D a ∪ touch c k D b ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
    rw [card_sdiff_of_subset sub]
    omega
  have link {a b z : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (hz : z ∈ P a b) :
      z ∉ W ∧ c.color a z = t ∧ c.color z b = t := by
    obtain ⟨dz,out⟩ := mem_sdiff.mp hz
    simp [touch,dz] at out
    exact ⟨disjoint_left.mp sep dz,(two _ ha _ dz).resolve_left out.1,
      (c.symmetric _ _).trans ((two _ hb _ dz).resolve_left out.2)⟩
  have force (a b : Vertex m) (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b)
      (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
      (eq : (L a ↔ L b) ∨ (L b ↔ L x)) : False := by
    have p := good hy ha ay.symm
    have q := good ha hb ab
    have z := good hb hx bx
    have h : ∃ i ∈ P y a, ∃ j ∈ P a b, ∃ d ∈ P b x, i ≠ j ∧ i ≠ d ∧ j ≠ d := by
      rcases eq with l|l
      · obtain ⟨i,hi,d,hd,j,hj,id,ij,dj⟩ := pick p.1 z.1 (q.2 l)
        exact ⟨i,hi,j,hj,d,hd,ij,id,dj.symm⟩
      · exact pick p.1 q.1 (z.2 l)
    obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := h
    obtain ⟨iw,yi,ia⟩ := link hy ha hi
    obtain ⟨jw,aj,jb⟩ := link ha hb hj
    obtain ⟨dw,bd,dx⟩ := link hb hx hd
    apply avoid
    apply cycle _ col yi ia aj jb bd dx
    simp;grind (splits := 60)
  by_cases h : (L u ↔ L v) ∨ (L v ↔ L x)
  · exact force u v hu.2.2 hv.2.2 uv hu.2.1 hu.1 hv.2.1 hv.1 h
  · exact force v u hv.2.2 hu.2.2 uv.symm hv.2.1 hv.1 hu.2.1 hu.1 (by tauto)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Two (c : Coloring m) (k t : Color) (A : Finset (Vertex m)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y = k ∨ c.color x y = t
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Full.add (f : Full c k D) {x : Vertex m} (h : ∀ a ∈ D, c.color x a = k) :
    Full c k (insert x D) := by
  intro u ui v vi ne
  rcases mem_insert.mp ui with rfl|hu <;> rcases mem_insert.mp vi with rfl|hv
  · exact False.elim (ne rfl)
  · exact h _ hv
  · exact (c.symmetric _ _).trans (h _ hu)
  · exact f _ hu _ hv ne
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extend_five (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : #W = 5) (fw : Full c k W)
    (modest : ∀ x ∈ W, #(touch c k D x) ≤ 1)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (ds : D ⊆ A) (ws : W ⊆ A) (za : z ∈ A) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  by_contra h
  have need {B : Finset (Vertex m)} (b : B ⊆ A) (bn : #B = 5) (fb : Full c k B)
      {x : Vertex m} (xa : x ∈ A) (xb : x ∉ B) : ∃ u ∈ B, c.color x u = t := by
    by_contra! no
    apply h
    refine ⟨insert x B,insert_subset xa b,by rw [card_insert_of_notMem xb,bn],fb.add ?_⟩
    exact fun a ha => (two x xa a (b ha) (fun e => xb (e.symm ▸ ha))).resolve_right (no a ha)
  obtain ⟨d,hd,zd⟩ := need ds n f za nz
  have dw := disjoint_left.mp sep hd
  have dz : d ≠ z := fun e => nz (e ▸ hd)
  have cross : ∃ u ∈ W, ∃ w ∈ W, u ≠ w ∧ c.color d u = t ∧ c.color z w = t := by
    obtain ⟨a,ha,da⟩ := need ws sz fw (ds hd) dw
    obtain ⟨b,hb,zb⟩ := need ws sz fw za nw
    by_contra! no
    have light {x : Vertex m} (xa : x ∈ A) (xw : x ∉ W) {q : Vertex m}
        (s : ∀ u ∈ W, u ≠ q → c.color x u ≠ t) : 4 ≤ #(touch c k W x) := by
      have sub : W ⊆ insert q (touch c k W x) := by
        intro i hi
        by_cases eq : i = q
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi,(two x xa i (ws hi)
            (fun e => xw (e.symm ▸ hi))).resolve_right (s _ hi eq)⟩))
      have := card_le_card sub
      have := card_insert_le q (touch c k W x)
      omega
    have e := light (ds hd) dw (q:=b) (fun u hu ne g => no u hu b hb ne g zb)
    have j := light za nw (q:=a) (fun w hw ne => no a ha w hw ne.symm da)
    have := (touch_pair fw sz avoid dw nw dz (by omega) (by omega)).2
    omega
  obtain ⟨u,hu,w,hw,uw,du,zw⟩ := cross
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sz])
  simp at out
  have pick {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (j : Vertex m) :
      ∃ p ∈ D, p ≠ d ∧ p ≠ j ∧ c.color a p = t ∧ c.color p b = t := by
    let B := touch c k D a ∪ touch c k D b
    have cap : #B ≤ 2 := (card_union_le ..).trans (Nat.add_le_add (modest _ ha) (modest _ hb))
    have lt : #(insert d (insert j B)) < #D := by
      have := card_insert_le d (insert j B)
      have := card_insert_le j B
      omega
    obtain ⟨p,hp,po⟩ := exists_mem_notMem_of_card_lt_card lt
    simp [B,touch,hp] at po
    have pd := disjoint_left.mp sep hp
    exact ⟨p,hp,po.1,po.2.1,(two _ (ws ha) _ (ds hp)
      (fun e => pd (e ▸ ha))).resolve_left po.2.2.1,
      (c.symmetric p b).trans ((two _ (ws hb) _ (ds hp)
        (fun e => pd (e ▸ hb))).resolve_left po.2.2.2)⟩
  obtain ⟨p,hp,pd,_,up,pv⟩ := pick hu hv d
  obtain ⟨q,hq,qd,qp,vq,qw⟩ := pick hv hw p
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ zd du up pv vq qw ((c.symmetric w z).trans zw)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem two_fives (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sub : D ⊆ A) (na : #A = 11) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  let Y := A \ D
  have ys : Y ⊆ A := sdiff_subset
  have sy : #Y = 6 := by unfold Y;rw [card_sdiff_of_subset sub,na,n]
  have sep : Disjoint D Y := disjoint_sdiff
  have inside {B : Finset (Vertex m)} (bs : B ⊆ Y) (sz : 4 ≤ #B)
      (mod : ∀ y ∈ B, #(touch c k D y) ≤ 2) : Full c k B := by
    have mis := moderate_miss f n avoid (sep.mono_right bs) sz mod
      (fun y hy d hd => two _ (ys (bs hy)) _ (sub hd)
        (fun e => disjoint_left.mp sep hd (e ▸ bs hy)))
    exact fun a ha b hb ne => (two _ (ys (bs ha)) _ (ys (bs hb)) ne).resolve_right
      (mis _ ha _ hb ne)
  by_cases sm : ∀ y ∈ Y, #(touch c k D y) ≤ 2
  · exact ⟨Y,ys,sy,inside (Subset.refl _) (by omega) sm⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  have nz := disjoint_left.mp sep.symm hz
  have mod (u : Vertex m) (hu : u ∈ Y.erase z) : #(touch c k D u) ≤ 1 := by
    obtain ⟨uz,uy⟩ := mem_erase.mp hu
    by_contra! bad
    have := (touch_pair f n avoid (disjoint_left.mp sep.symm uy) nz uz bad
      (by omega)).2
    omega
  have sz : #(Y.erase z) = 5 := by rw [card_erase_of_mem hz,sy]
  exact extend_five f n avoid (sep.mono_right (erase_subset ..)) sz
    (inside (erase_subset ..) (by omega) (fun u hu => (mod u hu).trans (by decide)))
    mod nz (by simp) sub ((erase_subset ..).trans ys) (ys hz) two
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem critical_eleven (mis : Missing c r A) (na : #A = 11) (avoid : ¬ HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #(A \ D) = 5 ∧ ∃ k t : Color,
      r ≠ k ∧ r ≠ t ∧ k ≠ t ∧ Two c k t A ∧ Full c k D ∧ Full c k (A \ D) ∧
      ∀ w ∈ A \ D, Rich c t D w := by
  obtain ⟨B,bs,sz,k,kr,fb⟩ := five_block mis na avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  have two : Two c k t A := fun a ha b hb ab =>
    (tri _).resolve_left (mis _ ha _ hb ab)
  obtain ⟨D,ds,n,fd⟩ := two_fives fb sz avoid bs na two
  have sw : #(A \ D) = 5 := by rw [card_sdiff_of_subset ds,na,n]
  have rich (w : Vertex m) (hw : w ∈ A \ D) : Rich c t D w := by
    obtain ⟨wa,nd⟩ := mem_sdiff.mp hw
    apply le_trans _ (scarce fd n avoid nd)
    apply card_le_card
    intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,(two _ wa _ (ds hd)
      (fun e => nd (e.symm ▸ hd))).resolve_right hc⟩
  have mw := rich_miss n avoid disjoint_sdiff (by omega) rich
  exact ⟨D,ds,n,sw,k,t,kr.symm,rt,kt,two,fd,fun a ha b hb ne =>
    (two _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1 ne).resolve_right (mw _ ha _ hb ne),rich⟩

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B D W X Y : Finset (Vertex 25)} {r : Color}

structure NearSplit (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U
  w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace NearSplit
variable (s : NearSplit c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : NearSplit c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,s.w5,s.d5,s.yw,s.xd⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hv.2.2) x u y
  obtain ⟨q,hq,vq,xq,qp,_,_⟩ := rich_common s.sd (s.xd _ hv.2.2) (s.xd _ hx) p x u
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  have := disjoint_left.mp s.dx hp
  have := disjoint_left.mp s.dx hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hz.2.2) w x y
    obtain ⟨q,hq,zq,vq,qp,qw,_⟩ := rich_common s.sw (s.yw _ hz.2.2) (s.yw _ hv) p w y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) w x y
    obtain ⟨q,hq,uq,xq,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) w x y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.dx hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem row_miss (sy : 3 ≤ #Y) {y : Vertex 25} (hy : y ∈ Y) :
    Missing c r (touch c r W y) := by
  intro a ha b hb ab col
  obtain ⟨wa,ya⟩ := mem_filter.mp ha
  obtain ⟨wb,yb⟩ := mem_filter.mp hb
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(Y.erase y) by
    rw [card_erase_of_mem hy];omega)
  obtain ⟨uy,hu⟩ := mem_erase.mp hu
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have aux {i j : Vertex 25} (wi : i ∈ W) (wj : j ∈ W) (ij : i ≠ j)
      (yi : c.color y i = r) (uj : c.color u j = r) (ijr : c.color i j = r) : False := by
    obtain ⟨p,hp,yp,vp,pi,pj,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) i j u
    obtain ⟨q,hq,vq,uq,qi,qj,qp⟩ := rich_common s.sw (s.yw _ hv) (s.yw _ hu) i j p
    have := disjoint_left.mp s.wy wi
    have := disjoint_left.mp s.wy wj
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply avoid
    apply cycle _ ijr ((c.symmetric _ _).trans uj) uq ((c.symmetric _ _).trans vq)
      vp ((c.symmetric _ _).trans yp) yi
    simp;grind (splits := 60)
  by_cases ua : c.color u a = r
  · exact aux wb wa ab.symm yb ua ((c.symmetric _ _).trans col)
  by_cases ub : c.color u b = r
  · exact aux wa wb ab ya ub col
  exact ab (card_le_one.mp (s.yw _ hu) _ (mem_filter.mpr ⟨wa,ua⟩) _ (mem_filter.mpr ⟨wb,ub⟩))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  by_cases sy : 3 ≤ #Y
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
    obtain ⟨vy,hv⟩ := mem_erase.mp hv
    have mm : Missing c r (X ∪ touch c r W v) := by
      apply mx.join (s.row_miss avoid sy hv)
      intro u hu w hw
      exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy
    have b := no_twelve avoid mm
    have sub : touch c r W v ⊆ W := filter_subset ..
    rw [card_union_of_disjoint (s.wx.symm.mono_right sub)] at b
    have lower : 5 ≤ #(touch c r W v) := (s.yw _ hv).many s.sw
    omega
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := touch c r U y
  have tu : T ⊆ U := filter_subset ..
  have many : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T touch
    omega
  have mm : Missing c r (X.erase x ∪ T) := by
    apply (mx.sub (erase_subset ..)).join (um.sub tu)
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (us (tu hw))
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (tu.trans us)),
    card_erase_of_mem hx] at b
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 10 ≤ #X) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := U.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ U := (erase_subset ..).trans (filter_subset ..)
  have tn : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T
    omega
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (um.sub sub)
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (us (sub hw)) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (sub.trans us))] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (total : #X + #Y = 13) : False := by
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact rich_miss s.sw avoid s.wy sy s.yw
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) x y z
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.wy hw
    have := disjoint_left.mp s.wy hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.dx hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := no_twelve avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end NearSplit
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem routes {a b p q u v z j : Vertex m}
    (nd : [a,p,q,u,v,b].Nodup) :
    let L := fun i h => ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))
    (L a p ∧ L p q ∧ L q u ∧ L u v ∧ L v b) ∨
    (L a q ∧ L q v ∧ L v p ∧ L p u ∧ L u b) := by
  simp at nd ⊢; grind (splits := 100)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem scarce_minus (full : Full c k W) (sw : #W = 5) (avoid : ¬HasMonoCycle c 7)
    {z x : Vertex m} (nz : z ∉ W) (rich : Rich c k W z)
    (nx : x ∉ insert z W) : #(touch c k (insert z W) x) ≤ 1 := by
  let D := insert z W
  have sz : #D = 6 := by unfold D; rw [card_insert_of_notMem nz,sw]
  obtain ⟨j,hj⟩ : ∃ j : Vertex m, ∀ i ∈ W, c.color z i ≠ k → i = j := by
    by_cases h : ∃ i ∈ W, c.color z i ≠ k
    · obtain ⟨i,hi,zi⟩ := h
      exact ⟨i,fun a ha za => card_le_one.mp rich _ (mem_filter.mpr ⟨ha,za⟩)
        _ (mem_filter.mpr ⟨hi,zi⟩)⟩
    · exact ⟨z,fun a ha za => (h ⟨a,ha,za⟩).elim⟩
  have link {i h : Vertex m} (hi : i ∈ D) (hh : h ∈ D) (ne : i ≠ h)
      (ok : ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))) : c.color i h = k := by
    rcases mem_insert.mp hi with rfl|wi <;> rcases mem_insert.mp hh with rfl|wh
    · exact False.elim (ne rfl)
    · by_contra col;exact ok (Or.inl ⟨rfl,hj _ wh col⟩)
    · rw [c.symmetric];by_contra col;exact ok (Or.inr ⟨hj _ wi col,rfl⟩)
    · exact full _ wi _ wh ne
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  change a ∈ D at da
  change b ∈ D at db
  change x ∉ D at nx
  by_contra ab
  have rest : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,db⟩),card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rest
  have h : ∀ i ∈ ({p,q,u,v} : Finset (Vertex m)), i ≠ b ∧ i ≠ a ∧ i ∈ D := by
    rw [← eq];simp
  obtain ⟨pb,pa,dp⟩ := h p (by simp)
  obtain ⟨qb,qa,dq⟩ := h q (by simp)
  obtain ⟨ub,ua,du⟩ := h u (by simp)
  obtain ⟨vb,va,dv⟩ := h v (by simp)
  have nd : [a,p,q,u,v,b].Nodup := by simp;grind
  apply avoid
  rcases routes (z:=z) (j:=j) nd with ⟨l1,l2,l3,l4,l5⟩|⟨l1,l2,l3,l4,l5⟩
  · apply cycle _ xa (link da dp pa.symm l1) (link dp dq pq l2) (link dq du qu l3)
      (link du dv uv l4) (link dv db vb l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)
  · apply cycle _ xa (link da dq qa.symm l1) (link dq dv qv l2) (link dv dp pv.symm l3)
      (link dp du pu l4) (link du db ub l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bend (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {x d u w : Vertex m} (nx : x ∉ D) (nw : x ∉ W)
    (hd : d ∈ D) (hu : u ∈ W) (nd : w ∉ D) (wx : w ≠ x) (uw : u ≠ w)
    (rb : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2)
    (xd : c.color x d = t) (du : c.color d u = t) (xw : c.color x w = t) : False := by
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sw])
  simp at out
  obtain ⟨p,hp,up,vp,pd,_,_⟩ := rich_common n (rich _ hu) (rich _ hv) d x w
  let B := D.filter fun i => c.color v i ≠ t
  let C := D.filter fun i => c.color w i ≠ t
  have lt : #(insert p (insert d (B ∪ C))) < #D := by
    have vb : #B ≤ 1 := rich _ hv
    change #C ≤ 2 at rb
    have := card_union_le B C
    have := card_insert_le d (B ∪ C)
    have := card_insert_le p (insert d (B ∪ C))
    omega
  obtain ⟨q,hq,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hq] at no
  have := disjoint_left.mp sep hd
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ xd du up ((c.symmetric _ _).trans vp) no.2.2.1
    ((c.symmetric _ _).trans no.2.2.2) ((c.symmetric _ _).trans xw)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem stay (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2) :
    ∀ w ∈ W, c.color z w ≠ t := by
  intro w hw zw
  obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({w} : Finset (Vertex m)) < #W by simp [sw])
  simp at uw
  let B := D.filter fun i => c.color u i ≠ t
  let C := D.filter fun i => c.color z i ≠ t
  have lt : #(B ∪ C) < #D := by
    have vb : #B ≤ 1 := rich _ hu
    change #C ≤ 2 at rb
    have := card_union_le B C
    omega
  obtain ⟨d,hd,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hd] at no
  exact bend n sw avoid sep rich nz nw hd hu (disjoint_left.mp sep.symm hw)
    (fun e => nw (e ▸ hw)) uw ((rich w hw).trans (by decide)) no.2
    ((c.symmetric _ _).trans no.1) zw
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_rich (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    (fd : Full c k D) (fw : Full c k W) (two : Two c k t (D ∪ W))
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W) (few : #(touch c r (D ∪ W) z) ≤ 1) :
    ∀ x ∉ D ∪ insert z W, Rich c r D x ∨ Rich c r (insert z W) x := by
  have rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2 := by
    have sub : (D.filter (fun i => c.color z i ≠ t)) ⊆ touch c k D z ∪ touch c r (D ∪ W) z := by
      intro i hi
      obtain ⟨di,col⟩ := mem_filter.mp hi
      rcases (tri _).elim Or.inl (fun h => Or.inr (h.resolve_right col)) with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ di,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨di,h⟩)
    have sk : #(touch c k D z) ≤ 1 := scarce fd n avoid nz
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add sk few))
  have rz : Rich c k W z := by
    apply le_trans _ few
    apply card_le_card
    intro i hi
    obtain ⟨wi,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_union_right _ wi,(tri _).resolve_right
      (fun h => stay n sw avoid sep rich nz nw rb i wi (h.resolve_left col))⟩
  intro x hx
  obtain ⟨xd,xw⟩ := not_or.mp (fun h => hx (mem_union.mpr h))
  by_cases no : ∀ d ∈ D, c.color x d ≠ t
  · left
    apply le_trans _ (scarce fd n avoid xd)
    apply card_le_card
    intro i hi
    obtain ⟨di,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨di,((tri _).resolve_left col).resolve_right (no _ di)⟩
  push Not at no
  obtain ⟨d,hd,xdt⟩ := no
  right
  apply le_trans _ (scarce_minus fw sw avoid nw rz xw)
  apply card_le_card
  intro w hw
  obtain ⟨hw,col⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hw,((tri _).resolve_left col).resolve_right ?_⟩
  intro xwt
  have dnw := disjoint_left.mp sep hd
  have dno : d ∉ insert z W := by simp [dnw,show d ≠ z from fun e => nz (e ▸ hd)]
  have bd := scarce_minus fw sw avoid nw rz dno
  have lt : #(insert w (touch c k (insert z W) d)) < #W := by
    have := card_insert_le w (touch c k (insert z W) d)
    omega
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [touch,hu] at out
  have du := (two _ (mem_union_left _ hd) _ (mem_union_right _ hu)
    (fun eq => dnw (eq.symm ▸ hu))).resolve_left out.2
  have nd : w ∉ D := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact disjoint_left.mp sep.symm h
  have bound : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2 := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact (rich w h).trans (by decide)
  exact bend n sw avoid sep rich xd (fun hi => xw (mem_insert_of_mem hi)) hd hu nd
    (fun eq => xw (eq ▸ hw)) out.1 bound xdt du xwt

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W : Finset (Vertex 25)} {r : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem not_covered (avoid : ¬HasMonoCycle c 7)
    (sd : #D = 6) (sw : #W = 6) (sep : Disjoint D W)
    (d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U)
    (w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U)
    (rich : ∀ x ∉ D ∪ W, Rich c r D x ∨ Rich c r W x) : False := by
  let U := univ \ (D ∪ W)
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint sep,sd,sw]
    rfl
  have total : #X + #Y = 13 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu =>
    (mem_sdiff.mp hu).2 (mem_union_left _ hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_union_right _ hw)
  have s : NearSplit c r D W X Y := by
    refine ⟨sd,sw,sep,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,d5,w5,
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eleven_contacts (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A)
    (na : #A = 11) (z : Vertex 25) (nz : z ∉ A) :
    2 ≤ #(touch c r A z) := by
  by_contra! bad
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis na avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have nd : z ∉ D := fun h => nz (ds h)
  have nw : z ∉ W := fun h => nz (mem_sdiff.mp h).1
  have eq : D ∪ W = A := union_sdiff_of_subset ds
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  have cover := near_rich n sw avoid sep rich fd fw (by rw [eq];exact two) tri nd nw
    (by rw [eq];omega)
  have sn : #(insert z W) = 6 := by rw [card_insert_of_notMem nw,sw]
  have sep' : Disjoint D (insert z W) := by simp [nd,sep]
  exact not_covered avoid n sn sep' ⟨D,Subset.refl _,by omega,mis.sub ds⟩
    ⟨W,subset_insert ..,by omega,mis.sub sdiff_subset⟩ cover

end Erdos556.Seven
end

-- SevenNoEleven
section
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r k t : Color} {q : ℕ}

def both (c : Coloring 25) (r : Color) (D : Finset (Vertex 25)) (x y : Vertex 25) :=
  D.filter fun d => c.color x d = r ∧ c.color y d = r

structure Panel (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) (q : ℕ) : Prop where
  level : 3 ≤ q
  sep : Disjoint D X
  rows : ∀ x ∈ X, q ≤ #(touch c r D x)
  shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → q ≤ #(both c r D x y) + 1
  outer : 4 ≤ #X → Missing c r X
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Panel.pick (p : Panel c r D X q) {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (a b : Vertex 25) (good : a = b ∨ 4 ≤ q) :
    ∃ d ∈ D, c.color x d = r ∧ c.color y d = r ∧ d ≠ a ∧ d ≠ b := by
  have num := p.shared _ hx _ hy ne
  have lev := p.level
  have lt : #({a,b} : Finset (Vertex 25)) < #(both c r D x y) := by
    by_cases eq : a = b
    · simp [eq];omega
    · have := good.resolve_left eq; simp [eq];omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp at out
  exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,out⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem all_three (sep : Disjoint D X) (avoid : ¬ HasMonoCycle c 7)
    (shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 3 ≤ #(both c r D x y))
    (size : 4 ≤ #X) : Missing c r X := by
  intro x hx y hy xy col
  have h : 1 < #((X.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  have pick {a b : Vertex 25} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) (j k : Vertex 25) :
      ∃ d ∈ D, c.color a d = r ∧ c.color d b = r ∧ d ≠ j ∧ d ≠ k := by
    have lt : #({j,k} : Finset (Vertex 25)) < #(both c r D a b) := by
      have := shared _ ha _ hb ne
      by_cases eq : j = k <;> simp [eq] <;> omega
    obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp at out
    obtain ⟨dm,da,db⟩ := mem_filter.mp hd
    exact ⟨d,dm,da,(c.symmetric _ _).trans db,out⟩
  obtain ⟨p,hp,yp,pu,_,_⟩ := pick hy hu.2.2 hu.1.symm x x
  obtain ⟨q,hq,uq,qv,qp,_⟩ := pick hu.2.2 hv.2.2 uv p p
  obtain ⟨d,hd,vd,dx,dp,dq⟩ := pick hv.2.2 hx hv.2.1 p q
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  have := disjoint_left.mp sep hd
  apply avoid
  apply cycle _ col yp pu uq qv vd dx
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem panel_six (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u) (fd : Full c k D)
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    (dx : Disjoint D X) (wx : Disjoint W X)
    (hit : ∀ x ∈ X, ∃ w ∈ W, c.color x w = t) (lo : 3 ≤ q) (hi : q ≤ 4) :
    Panel c r D X q := by
  let E := D.filter fun d => #(touch c t W d) ≤ 1
  have small : #E ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨da,ta⟩ := mem_filter.mp ha
    obtain ⟨db,tb⟩ := mem_filter.mp hb
    obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
      (show #(touch c t W a ∪ touch c t W b) < #W by
        have := card_union_le (touch c t W a) (touch c t W b)
        omega)
    simp [touch,hu] at out
    exact card_le_one.mp (rich _ hu) _ (mem_filter.mpr ⟨da,fun h =>
      out.1 ((c.symmetric _ _).trans h)⟩) _ (mem_filter.mpr ⟨db,fun h =>
        out.2 ((c.symmetric _ _).trans h)⟩)
  have reds {x : Vertex 25} (hx : x ∈ X) {d : Vertex 25} (hd : d ∈ D)
      (de : d ∉ E) (dk : d ∉ touch c k D x) : c.color x d = r := by
    apply (tri _).resolve_right
    rintro (h|h)
    · exact dk (mem_filter.mpr ⟨hd,h⟩)
    obtain ⟨w,hw,xw⟩ := hit _ hx
    have many : 1 < #(touch c t W d) := lt_of_not_ge (fun cap => de (mem_filter.mpr ⟨hd,cap⟩))
    obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex 25)) < #(touch c t W d) by simpa using many)
    simp at uw
    exact bend n sw avoid sep rich (disjoint_left.mp dx.symm hx) (disjoint_left.mp wx.symm hx)
      hd (mem_filter.mp hu).1 (disjoint_left.mp sep.symm hw)
      (fun e => disjoint_left.mp wx hw (e.symm ▸ hx)) uw
      ((rich _ hw).trans (by decide)) h (mem_filter.mp hu).2 xw
  have sk {x : Vertex 25} (hx : x ∈ X) : #(touch c k D x) ≤ 1 :=
    scarce fd n avoid (disjoint_left.mp dx.symm hx)
  have shared (x : Vertex 25) (hx : x ∈ X) (y : Vertex 25) (hy : y ∈ X) :
      3 ≤ #(both c r D x y) := by
    let U := E ∪ touch c k D x ∪ touch c k D y
    have cap : #U ≤ 3 := (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add small (sk hx))) (sk hy))
    have sub : D ⊆ U ∪ both c r D x y := by
      intro i hi
      by_cases h : i ∈ U
      · exact mem_union_left _ h
      simp only [U,mem_union,not_or] at h
      exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1.1 h.1.2,reds hy hi h.1.1 h.2⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    omega
  refine ⟨lo,dx,?_,fun x hx y hy _ => hi.trans (Nat.add_le_add_right (shared x hx y hy) 1),
    all_three dx avoid (fun x hx y hy _ => shared x hx y hy)⟩
  intro x hx
  have sub : D ⊆ (E ∪ touch c k D x) ∪ touch c r D x := by
    intro i hi
    by_cases h : i ∈ E ∪ touch c k D x
    · exact mem_union_left _ h
    simp only [mem_union,not_or] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1 h.2⟩)
  have cap := (card_union_le E (touch c k D x)).trans (Nat.add_le_add small (sk hx))
  have := (card_le_card sub).trans (card_union_le ..)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem panel_five (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7) (fw : Full c k W)
    (wy : Disjoint W Y) (lo : 3 ≤ q) (hi : q ≤ 4)
    (alt : ∀ y ∈ Y, ∀ w ∈ W, c.color y w = k ∨ c.color y w = r)
    (sm : ∀ y ∈ Y, #(touch c k W y) + q ≤ 5) :
    Panel c r W Y q := by
  have small (y : Vertex 25) (hy : y ∈ Y) : #(touch c k W y) ≤ 2 := by
    have := sm _ hy;omega
  refine ⟨lo,wy,?_,?_,fun size => moderate_miss fw sw avoid wy size small alt⟩
  · intro y hy
    have sub : W ⊆ touch c k W y ∪ touch c r W y := by
      intro w hw
      rcases alt _ hy _ hw with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    have := sm y hy
    omega
  intro a ha b hb ab
  let U := touch c k W a ∪ touch c k W b
  have cap : #U + q ≤ 6 := by
    have num : #U ≤ 3 := (common_three fw sw avoid (disjoint_left.mp wy.symm ha)
      (disjoint_left.mp wy.symm hb) ab (small _ ha) (small _ hb)).1
    have h : #U ≤ #(touch c k W a) + #(touch c k W b) := card_union_le ..
    have := sm _ ha
    have := sm _ hb
    omega
  have sub : W ⊆ U ∪ both c r W a b := by
    intro w hw
    by_cases h : w ∈ U
    · exact mem_union_left _ h
    simp [U,touch,hw] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hw,(alt _ ha _ hw).resolve_left h.1,
      (alt _ hb _ hw).resolve_left h.2⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  omega

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

structure Panels (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) (q : ℕ) : Prop where
  x : Panel c r D X q
  y : Panel c r W Y q
  dw : Disjoint D W
  dy : Disjoint D Y
  wx : Disjoint W X
  xy : Disjoint X Y
  m : Missing c r (D ∪ W)
  inner : #D + #W = 11
  outer : #X + #Y + q = 17
  top : q ≤ 4

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : Panels c r W D Y X q :=
  ⟨s.y,s.x,s.dw.symm,s.wx,s.dy,s.xy.symm,by rw [union_comm];exact s.m,
    by have := s.inner;omega,by have := s.outer;omega,s.top⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_⟩ := s.x.pick hu hv.2.2 hv.1.symm x x (.inl rfl)
  obtain ⟨q,hq,vq,xq,qp,_⟩ := s.x.pick hv.2.2 hx hv.2.1 p p (.inl rfl)
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  have := disjoint_left.mp s.x.sep hp
  have := disjoint_left.mp s.x.sep hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) (good : u ≠ x ∨ 4 ≤ q) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_⟩ := s.y.pick hy hz.2.2 hz.2.1.symm w w (.inl rfl)
    obtain ⟨q,hq,zq,vq,qp,qw⟩ := s.y.pick hz.2.2 hv hz.1 p w (.inr (good.resolve_left (not_not.mpr rfl)))
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.y.sep hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_⟩ := s.y.pick hy hv vy.symm w w (.inl rfl)
    obtain ⟨q,hq,uq,xq,_,_⟩ := s.x.pick hu hx ux w w (.inl rfl)
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.x.sep hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem edge_large {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) : 5 ≤ #Y := by
  have mm : Missing c r (X.erase x ∪ touch c r W y) := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join
      (s.m.sub ((filter_subset ..).trans subset_union_right))
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  have sub : touch c r W y ⊆ W := filter_subset ..
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub),card_erase_of_mem hx] at b
  have := s.y.rows _ hy
  have := s.outer
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

noncomputable def active (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) :=
  D.filter fun d => ∃ x ∈ X, c.color x d = r
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem active_sub : active c r D X ⊆ D := filter_subset ..

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pack {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 4 ≤ #Y) :
    #X + #D + #(active c r W Y) ≤ 12 + #(active c r D X) ∧
    (#X + #D + #(active c r W Y) = 12 + #(active c r D X) →
      2 ≤ #(touch c r W x)) := by
  let U := active c r D X
  let V := active c r W Y
  let B := (D \ U) ∪ V
  let T := X.erase x ∪ B
  have us : U ⊆ D := active_sub
  have vs : V ⊆ W := active_sub
  have bs : B ⊆ D ∪ W := union_subset_union sdiff_subset vs
  have xb : Disjoint X B := disjoint_union_right.mpr
    ⟨s.x.sep.symm.mono_right sdiff_subset,s.wx.symm.mono_right vs⟩
  have quiet {a : Vertex 25} (ha : a ∈ X) {d : Vertex 25} (hd : d ∈ D \ U) :
      c.color a d ≠ r := fun h => (mem_sdiff.mp hd).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,a,ha,h⟩)
  have mi : Missing c r T := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join (s.m.sub bs)
    intro u hu w hw
    obtain ⟨ux,xu⟩ := mem_erase.mp hu
    rcases mem_union.mp hw with hw|hw
    · exact quiet xu hw
    obtain ⟨ww,v,hv,vw⟩ := mem_filter.mp hw
    by_cases vy : v = y
    · subst v;exact s.no_self avoid hx xu hy ww ux col vw (by omega)
    · exact s.no_other avoid hx xu hy hv ww vy col vw (by omega) (.inl ux)
  have sz : #T = (#X - 1) + (#D - #U + #V) := by
    unfold T B
    rw [card_union_of_disjoint (xb.mono_left (erase_subset ..)),
      card_union_of_disjoint (s.dw.mono sdiff_subset vs),
      card_erase_of_mem hx,card_sdiff_of_subset us]
  have cap := no_twelve avoid mi
  have ub := card_le_card us
  change #X + #D + #V ≤ 12 + #U ∧ (#X + #D + #V = 12 + #U → _)
  refine ⟨by omega,?_⟩
  intro eq
  have nx : x ∉ T := by simp [T,disjoint_left.mp xb hx]
  apply le_trans (eleven_contacts avoid mi (by omega) x nx)
  apply card_le_card
  intro z hz
  obtain ⟨zt,xz⟩ := mem_filter.mp hz
  rcases mem_union.mp zt with h|h
  · exact ((s.x.outer sx) _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm xz).elim
  rcases mem_union.mp h with h|h
  · exact (quiet hx h xz).elim
  · exact mem_filter.mpr ⟨vs h,xz⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_cross (sw : #W = 5) : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have top := s.top
  have tot := s.outer
  have inner := s.inner
  have rev := (c.symmetric y x).trans col
  have sx : 4 ≤ #X := by
    by_contra! h
    have := s.swap.edge_large avoid hy hx rev (by omega)
    omega
  have sy := s.edge_large avoid hx hy col sx
  have p := s.pack avoid hx hy col sx (by omega)
  have b := (s.swap.pack avoid hy hx rev (by omega) sx).1
  have lev : 4 ≤ q := by omega
  have many := p.2 (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have sep : Disjoint (touch c r W x) (touch c r W v) := by
    apply disjoint_left.mpr
    intro w wx wv
    exact s.no_other avoid hx hx hy hv (mem_filter.mp wx).1 vy col (mem_filter.mp wv).2
      (by omega) (.inr lev) (mem_filter.mp wx).2
  have sub : touch c r W x ∪ touch c r W v ⊆ W := union_subset (filter_subset ..) (filter_subset ..)
  have cap := card_le_card sub
  rw [card_union_of_disjoint sep] at cap
  have := s.y.rows _ hv
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair (sx : 14 ≤ #X + q) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := touch c r W y
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : q ≤ #T := s.y.rows _ hy
  have top := s.top
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((s.x.outer (by omega)).sub (erase_subset ..)).join
      (s.m.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub)] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem impossible (sx : 7 ≤ #X) (nc : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r) : False := by
  have tot := s.outer
  have top := s.top
  have mx := s.x.outer (by omega)
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact s.y.outer sy
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_⟩ := s.x.pick hu hx ux x x (.inl rfl)
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.y.sep hw
    have := disjoint_left.mp s.y.sep hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.x.sep hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := no_twelve avoid (mx.join my nc)
  rw [card_union_of_disjoint s.xy] at h
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W X Y : Finset (Vertex 25)} {r k t : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem trim (avoid : ¬HasMonoCycle c 7) (sz : #W = 5) (fw : Full c k W)
    (wy : Disjoint W Y) :
    ∃ T ⊆ Y, ∃ q : ℕ, 3 ≤ q ∧ q ≤ 4 ∧ #T + q = #Y + 3 ∧
      ∀ y ∈ T, #(touch c k W y) + q ≤ 5 := by
  by_cases sm : ∀ y ∈ Y, #(touch c k W y) ≤ 2
  · exact ⟨Y,Subset.refl _,3,by decide,by decide,rfl,fun y hy => Nat.add_le_add_right (sm y hy) 3⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  refine ⟨Y.erase z,erase_subset ..,4,by decide,by decide,?_,?_⟩
  · have := card_pos.mpr ⟨z,hz⟩
    rw [card_erase_of_mem hz]
    omega
  intro y hy
  obtain ⟨yz,hy⟩ := mem_erase.mp hy
  by_contra! bad
  have := (touch_pair fw sz avoid (disjoint_left.mp wy.symm hy)
    (disjoint_left.mp wy.symm hz) yz (by omega) (by omega)).2
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_eleven (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A) : #A ≤ 10 := by
  have cap := no_twelve avoid mis
  by_contra! h
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis (by omega) avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  let U := univ \ A
  let X := U.filter fun x => ∃ w ∈ W, c.color x w = t
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have yu : Y ⊆ U := sdiff_subset
  have nu : #U = 14 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 14
    omega
  have total : #X + #Y = 14 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (ds hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  obtain ⟨T,ts,q,lo,hi,tn,tm⟩ := trim avoid sw fw (wu.mono_right yu)
  have left : Panel c r D X q :=
    panel_six n sw avoid sep rich fd tri (du.mono_right xu) (wu.mono_right xu)
      (fun _ hx => (mem_filter.mp hx).2) lo hi
  have right : Panel c r W T q := by
    refine panel_five sw avoid fw (wu.mono_right (ts.trans yu)) lo hi ?_ tm
    intro y hy w hw
    rcases tri (c.color y w) with e|e|e
    · exact .inr e
    · exact .inl e
    · exact ((mem_sdiff.mp (ts hy)).2 (mem_filter.mpr ⟨yu (ts hy),w,hw,e⟩)).elim
  have xy : Disjoint X Y := disjoint_sdiff
  have s : Panels c r D W X T q :=
    ⟨left,right,sep,du.mono_right (ts.trans yu),wu.mono_right xu,xy.mono_right ts,
      mis.sub (union_subset ds sdiff_subset),by omega,by omega,hi⟩
  have cross := s.no_cross avoid sw
  by_cases sx : 7 ≤ #X
  · exact s.impossible avoid sx cross
  · exact s.swap.impossible avoid (by omega) (fun y hy x hx e =>
      cross _ hx _ hy ((c.symmetric _ _).trans e))

end Erdos556.Seven
end
end
theorem result : (∀ e : Fin 9 → Fin 9 → Bool, (∀ i j, e i j = e j i) →
    ∃ a b c d f : Fin 9,
      let ok := fun x y : Fin 9 => (x.val+1)%9 ≠ y.val ∧ (y.val+1)%9 ≠ x.val
      ([a,b,c,d,f].Nodup ∧ ok a b ∧ ok b c ∧ ok c d ∧ ok d f ∧ ok f a) ∧
      e a b = e b c ∧ e a b = e c d ∧ e a b = e d f ∧ e a b = e f a) →
  ∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10 := by
  intro chord c sy avoid r A mis
  letI : Fact ChordCycle := ⟨chord⟩
  apply Erdos556.Seven.no_eleven (c:=⟨c,sy⟩) (r:=r) _ mis
  rintro ⟨f,k,h,e⟩
  exact avoid ⟨f,k,fun {_ _} h' => h _ _ h',e⟩

end MissingColour

theorem OMA.solution : OMA.R_oeis_a389335_R2_H2_R1.H1 := by
  have h := Chords.result
  exact ⟨Pentagon.result h, MissingColour.result h⟩
