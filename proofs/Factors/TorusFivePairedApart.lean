import TorusFivePairedRep

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {D P : Point} {t : ZMod p}

def sister (a k : ℕ) (u : ℤ) (P : Point) : Point := (0,stripe k u P+2^(a+k))

theorem Flat.moves (base : Flat B z t (a+k)) (e : Represents a k u D) (f : Column B z b F)
    (close : Agree (a+k) (stripe k u P) (stripe k u (B.f (F t)))) :
    Torus.Paired.moves B z b F P (sister a k u P) D := by
  intro r good
  rw [e.on,e.on,show a+1+k=a+k+1 by omega]
  have h := close.trans (base.stripe_eq f u _ good)
  by_cases q : Agree (a+k+1) (stripe k u P) (stripe k u (B.f (F r)))
  · exact Or.inl q
  exact Or.inr (by simpa only [sister,stripe,mul_zero,sub_zero] using (flip h q).symm)

theorem Flat.apart (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (f : Column B z b F) (g : Column B z c G) (ne : ¬Agree (a+1) b c) :
    ¬Agree (a+1+k) (stripe k u (B.f (F t))) (stripe k u (B.f (G t))) := by
  intro eq
  obtain ⟨D,d,e⟩ := beam.exists
  let P := B.f (F t)
  have pick := f.both_dense g h d ne (base.moves e f (P:=P) (by rfl))
    (base.moves e g (down eq (by omega)))
  apply f.ne g ne t t
  exact inject (B.paired h.odd P d) pick.1 ((e.on _ _ _).mpr (by rfl)) ((e.on _ _ _).mpr eq)
    ((f.x t).trans (g.x t).symm) ((f.y t).trans (g.y t).symm)

theorem Flat.separate (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    {i j} (xi : B.X i=t) (yi : B.Y i=z) (xj : B.X j=t) (yj : B.Y j=z)
    (eq : Agree (a+1+k) (stripe k u (B.f i)) (stripe k u (B.f j))) : i=j := by
  obtain ⟨F,f,fi⟩ := B.column h.odd i
  obtain ⟨G,g,gj⟩ := B.column h.odd j
  rw [xi] at fi
  rw [xj] at gj
  rw [yi] at f
  rw [yj] at g
  by_contra n
  have ne : ¬Agree (a+1) (B.x i) (B.x j) := by
    intro e
    rw [←fi,←gj,f.unique g h.odd e] at n
    contradiction
  exact base.apart h beam f g ne (by rw [fi,gj];exact eq)

#print axioms Flat.separate
end Torus.Paired
