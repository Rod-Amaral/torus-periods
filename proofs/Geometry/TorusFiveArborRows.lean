import TorusFiveArborRate
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def roomFor (M:Map') (x y:ℕ) (i u:K) :=
  ask (M i u) (slack x (beam (loadMap M) i u 1)) (slack y (beam (loadMap M) i u 2))

def fitsRow (M:Map') (x y rem:ℕ) (F:ℕ→ℕ) :=
  ∀i u:K,0<points (M i u) →
    beam (loadMap M) i u 1≤x ∧ beam (loadMap M) i u 2≤y ∧
    beam (loadMap M) i u 0+3*F (roomFor M x y i u)≤rem
instance (M:Map') (x y rem:ℕ) (F:ℕ→ℕ) : Decidable (fitsRow M x y rem F):=by
  unfold fitsRow;infer_instance

theorem rowLimits (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2)
      (remain z C h p (d+1)) (rate B (d+1)):=by
  intro i u H
  have E:ActiveAt z h i (augment p (d+1+1) u) (d+1):=by
    apply (active _ _ _ _ _).mpr
    exact lt_of_lt_of_eq H (nextSize z C h i p d u)
  unfold roomFor
  rw [layoutSize]
  refine ⟨(availableBeam cap g 1 (by decide) E).1,(availableBeam cap g 2 (by decide) E).1,?_⟩
  have T:=priceToEnd cap g h i p u H
  dsimp only at T
  have F:=pay_same z C (keep p d u)
  rw [←F,show addDigit p d u=augment p (d+1+1) u from rfl,at_digit,nextRoom,nextRoom] at T
  unfold remain layout
  rw [show d+1+1=d+2 from rfl] at T ⊢
  omega

theorem rowEarly (cap:Plan z B C) (g:d+1<B) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2)
      (remain z C h p (d+1)) id:=by
  have E:rate B (d+1)=id:=by funext n;simp [rate,ne_of_lt g]
  rw [←E]
  exact rowLimits cap g.le h p

theorem rowLate (cap:Plan z B C) (g:d+1≤B) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2)
      (remain z C h p (d+1)) terminalRate:=by
  intro i u E
  obtain ⟨U,V,W⟩:=rowLimits cap g h p i u E
  refine ⟨U,V,?_⟩
  have L (n:ℕ):terminalRate n≤rate B (d+1) n:=by
    unfold rate
    split
    · exact le_rfl
    unfold terminalRate;split <;> omega
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (L _)) _) W

#print axioms rowEarly
#print axioms rowLate

end Torus.Pencil.Fuse.Arbor
