import TorusFiveRidgeBoard
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

def Board.S (F:Board q a b t) (i:Ix q t) : ZMod (2^a) := F.h i
def Board.E (F:Board q a b t) (i:Ix q t) : ZMod (q^b) := F.h i
def Board.tiny (F:Board q a b t) (i:Ix q t) : Point := loc i.2.2 (F.h i / (q^b:ℕ))

variable {F:Board q a b t} {i j k:Ix q t}

theorem forbid (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (label:i.1=j.1 ∨ i.1=k.1 ∨ j.1=k.1)
    (L:Line 2 (2^a) (loc i.2.1 (F.h i)) (loc j.2.1 (F.h j)) (loc k.2.1 (F.h k)))
    (e:F.E j=F.E i) (f:F.E k=F.E i)
    (M:Line q q (F.tiny i) (F.tiny j) (F.tiny k)) : False := by
  have g : Line q (q^(b+1)) (loc i.2.2 (F.h i)) (loc j.2.2 (F.h j)) (loc k.2.2 (F.h k)) := by
    rw [pow_succ]
    exact Fair.raise ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp f) M
  obtain ⟨h,r,s⟩ := F.ok i j k ij ik jk L g
  tauto

theorem cap_size [Fact q.Prime] (odd:2<q) {ι:Type} [Fintype ι] (g:ι → Point) (good:Cap q q g) :
    Fintype.card ι ≤ q+1 := by
  have hp := (Fact.out : q.Prime)
  have e := (Fintype.equivFin ι).symm
  have H := le_tau (m:=q) (n:=q) (k:=Fintype.card ι) hp.pos
    ⟨fun i => g (e i),fun _ _ _ ij ik jk => good _ _ _ (e.injective.ne ij)
      (e.injective.ne ik) (e.injective.ne jk)⟩
  rw [plane _ hp odd] at H
  exact H

abbrev Row (t:ℕ) := Fin t × ZMod 2
def pos (r:Row t) (u:ZMod q) : Ix q t := (r.1,r.2,u)
def Board.e (F:Board q a b t) (r:Row t) := F.E (pos r 0)
def Board.Solid (F:Board q a b t) (r:Row t) := ∀ u:ZMod q, F.E (pos r u) = F.e r
variable [NeZero q]
def Board.pal (F:Board q a b t) (r:Row t) := univ.image (fun u => F.S (pos r u))


end Torus.Duplex.Ridge
