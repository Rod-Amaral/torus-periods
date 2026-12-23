import TorusFiveRidgeLift
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Mirror.Spin Strips
variable [Fact q.Prime] {F:Board q a b t} {P Q:Row t}

def Board.ordinate (F:Board q a b t) (P:Row t) (u:ZMod q) : ZMod q :=
  ((F.h (pos P u) / (q^b:ℕ) : ℤ):ZMod q)

def Board.proj (F:Board q a b t) (P:Row t) (u:ZMod q) : Point :=
  loc P.2 (F.h (pos P u))

theorem point_eq (F:Board q a b t) (P:Row t) (u:ZMod q) :
    xy q (F.tiny (pos P u))=Parabola.pt (F.ordinate P) u := by
  simp [xy,Board.tiny,pos,loc,Parabola.pt,Board.ordinate]

theorem arc (h:F.Solid P) : Arc (Parabola.graph (F.ordinate P)) := by
  intro l hl m hm n hn lm ln mn e
  obtain ⟨u,_,rfl⟩ := mem_image.mp hl
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  obtain ⟨w,_,rfl⟩ := mem_image.mp hn
  have ne {i j:ZMod q} (g:Parabola.pt (F.ordinate P) i≠Parabola.pt (F.ordinate P) j) :
      pos P i ≠ pos P j := fun z => g (congrArg _ (Prod.mk.inj (Prod.mk.inj z).2).2)
  apply forbid (ne lm) (ne ln) (ne mn) (Or.inl rfl) (vertical P.2 _ _ _)
    ((h v).trans (h u).symm) ((h w).trans (h u).symm)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  exact e

theorem clear (x:P.2≠Q.2) (p:F.Solid P) (r:F.Solid Q) (eq:F.e P=F.e Q) :
    Clear 2 a (F.ordinate P) (F.ordinate Q) (F.proj P) (F.proj Q) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro u v w uv E L
  apply forbid (i:=pos P u) (j:=pos P v) (k:=pos Q w)
    (by simp [pos,uv]) (by simp [pos,x]) (by simp [pos,x]) (Or.inl rfl)
    L ((p v).trans (p u).symm) ((r w).trans (eq.symm.trans (p u).symm))
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  exact E

theorem all_values (big:89≤q) (x:P.2≠Q.2) (p:F.Solid P) (r:F.Solid Q) (eq:F.e P=F.e Q) :
    (F.pal P).card=q := by
  have R := clear x p r eq
  have S := clear x.symm r p eq.symm
  have c := Duo.coincide Nat.prime_two (Duo.sufficient big) (arc p) (arc r) R S
  have inj : Function.Injective (fun u => F.S (pos P u)) := by
    intro u v e
    by_contra n
    exact R.free u v u n (by rw [c];simp [det]) (Fair.twin e)
  rw [Board.pal,card_image_of_injective _ inj,card_univ,ZMod.card]

#print axioms all_values
end Torus.Duplex.Ridge
