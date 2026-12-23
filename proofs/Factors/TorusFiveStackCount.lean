import TorusFiveStackProduct
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


theorem two_line (a b:ℕ) (g:Bool → Point) (i j k:Bool) :
    Line a b (g i) (g j) (g k) := by
  let t (j:Bool) : ℤ:=if j=i then 0 else 1
  refine ⟨t j,t k,(g (!i)).1-(g i).1,(g (!i)).2-(g i).2,?_⟩
  cases i <;> cases j <;> cases k <;> simp [t]

theorem Rule.separate [Fact p.Prime] (s : Rule a b p f) (h:Uniform (a*p) (b*p^2) f)
    (co:(a*b).Coprime (p*p^2)) (odd:2<p) {i j:I} (r:col p (f i)=col p (f j))
    (e:low p (f i)=low p (f j)) : i=j := by
  by_contra ne
  let g (t:Bool) : I:=if t then i else j
  have v (t:Bool) : low p (f (g t))=low p (f j) := by cases t <;> simp [g,e]
  have no (t w:Bool) (x:(f (g t)).1 ≡ (f (g w)).1 [ZMOD a]) : t=w := by
    have rr : col p (f (g t))=col p (f (g w)) := by cases t <;> cases w <;> simp [g,r]
    have eq := s.unique _ _ x ((v t).trans (v w).symm) rr
    cases t <;> cases w <;> simp [g,ne,Ne.symm ne] at eq ⊢
  let J := Bool × ZMod p
  choose F x z d using fun t:J => s.copy (g t.1) t.2
  have inj : Function.Injective F := by
    intro t w eq
    have l:=x t
    rw [eq] at l
    exact Prod.ext (no _ _ (l.symm.trans (x w)))
      ((d t).symm.trans (by rw [eq,d]))
  have q (t:J) : Same a b (f (F t)) (f (g t.1)):=s.stable _ _ (x t) (z t)
  have theta (t:J) : low p (f (F t))=low p (f j) := (z t).trans (v t.1)
  have L (t w k:J) : Line a b (f (F t)) (f (F w)) (f (F k)) :=
    line_congr (q t).1.symm (q t).2.symm (q w).1.symm (q w).2.symm
      (q k).1.symm (q k).2.symm (two_line _ _ (f ∘ g) t.1 w.1 k.1)
  let u := (Fintype.equivFin J).symm
  have cap:HasCap p p (Fintype.card J) := by
    refine ⟨fun i=>Paired.reduce p (f (F (u i))),?_⟩
    intro x y w xy xw yw T
    exact h.2 _ _ _ (inj.ne (u.injective.ne xy)) (inj.ne (u.injective.ne xw))
      (inj.ne (u.injective.ne yw)) ((Torus.split co _ _ _).mpr ⟨L _ _ _,
        Paired.restore ((theta _).trans (theta _).symm)
          ((theta _).trans (theta _).symm) T⟩)
  have bd:=le_tau (Tree.prime p).pos cap
  rw [plane p (Tree.prime p) odd,
    Fintype.card_prod,Fintype.card_bool,ZMod.card] at bd
  omega

theorem Rule.bound [Fact p.Prime] (s : Rule a b p f) (h:Uniform (a*p) (b*p^2) f)
    (co:(a*b).Coprime (p*p^2)) (ha:0<a) (odd:2<p) : 2*a≤p := by
  have w := (h.slice co ha (Tree.prime p).pos 0).1
  have inj : Function.Injective (fun i:portion f (0:ZMod p) => low p (f i.val)) :=
    fun i j eq => Subtype.ext (s.separate h co odd
      ((part.mp i.property).trans (part.mp j.property).symm) eq)
  have t:= Fintype.card_le_of_injective _ inj
  rwa [w,ZMod.card] at t

#print axioms Rule.bound
end Torus.Stack
