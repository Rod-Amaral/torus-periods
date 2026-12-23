import TorusFiveRelayFold
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open Fair (dig baseEq digitEq switch twin ray)

omit [Fact q.Prime] in
theorem Board.bin_inj (F:Board q a b t) (xy:x≠y) (u:ZMod q) :
    Function.Injective (fun i=>F.S (i,x,u)) := by
  intro i j e
  by_contra n
  exact (F.ok (i,x,u) (j,x,u) (i,y,u) (by simp [n]) (by simp [xy])
    (by simp [Ne.symm n]) (twin e) (vertical u _ _ _)).2.1 rfl

theorem SplitPair.steady {f g:ZMod q→ℤ} (h:SplitPair q b f g)
    (a:∀ u v,f u ≡ f v [ZMOD (q^b:ℕ)]) :
    ∃ d<b, (∀ u v, f u ≡ g v [ZMOD (q^d:ℕ)]) ∧
      (∀ u v,dig q (q^d) (f u) ≠ dig q (q^d) (g v)) ∧
      ∀ u v,dig q (q^d) (g u) = dig q (q^d) (g v) := by
  obtain ⟨d,l,c,n,G,_⟩:=h
  have E (u v):dig q (q^d) (f u) = dig q (q^d) (f v):= digitEq (Fact.out:q.Prime).pos l (a u v)
  refine ⟨d,l,c,fun u v=>?_,?_⟩
  · rw [E u v];exact n v
  intro u v
  exact (G u v).resolve_left (by rw [←E u v]; exact (n u).symm)

theorem Board.corridor (F:Board q a b t) (odd:2<q) (hi:F.Solid (i,x)) (ne:i≠j) :
    ∃ d<b, (∀ u v,F.h (i,x,u) ≡ F.h (j,x,v) [ZMOD (q^d:ℕ)]) ∧
    (∀ u v,dig q (q^d) (F.h (i,x,u)) ≠ dig q (q^d) (F.h (j,x,v))) ∧
    ∀ u v,dig q (q^d) (F.h (j,x,u))=dig q (q^d) (F.h (j,x,v)) := by
  apply ((F.sheet univ x).split odd (mem_univ i) (mem_univ j) ne).steady
  intro r s
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp ((hi r).trans (hi s).symm)

#print axioms Board.corridor

end Torus.Duplex.Ridge
