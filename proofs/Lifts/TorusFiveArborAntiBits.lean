import TorusFiveArborAntiPair
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

variable [Fact p.Prime]

def pos (x:Item m p):ZMod p:=x.2.val

def value (x:Item m p):ZMod p:=pos x^2+x.1.2.val*pos x

theorem col_inj (E:pos x=pos y):x.2=y.2:=by
  exact Fin.ext ((ZMod.natCast_eq_natCast_iff ..).mp E |>.eq_of_lt_of_lt x.2.isLt y.2.isLt)

theorem low_bit (x:Item m p):bottom p graph x=(base x.1:ZMod p):=by
  simp [bottom,graph]

theorem abscissa (x:Item m p):first p graph x=pos x:=by simp [first,graph,pos]

theorem high_bit (M:2*m≤p) (x:Item m p):top p graph x=value x:=by
  have E:(graph x).2=(base x.1:ℤ)+p*(x.2.val^2+x.1.2.val*x.2.val:ℕ):=by
    simp [graph]
  have L:(base x.1:ℤ)/(p:ℤ)=0:=Int.ediv_eq_zero_of_lt (by positivity)
    (by exact_mod_cast (below x.1).trans_le M)
  have N:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [top,E,Int.add_mul_ediv_left _ _ N,L,zero_add]
  simp [value,pos]

theorem agree (M:2*m≤p) (I:x≠y) (J:x.1=y.1)
    (H:Line p (p^2) (graph x) (graph y) (graph z)):base x.1=base z.1:=by
  have L:Line p p (graph x) (graph y) (graph z):=by
    obtain ⟨i,j,u,v,A,B,C,D⟩:=H
    have E:=Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by decide:(2:ℕ)≠0))
    exact ⟨i,j,u,v,A,B.of_dvd E,C,D.of_dvd E⟩
  rw [plane_line (prime p)] at L
  change (first p graph y-first p graph x)*(bottom p graph z-bottom p graph x)=
    (bottom p graph y-bottom p graph x)*(first p graph z-first p graph x) at L
  rw [abscissa,abscissa,low_bit,low_bit,low_bit,J,sub_self,zero_mul] at L
  have Y:pos y≠pos x:=fun X=>I (Prod.ext J (col_inj X.symm))
  have A:=(sub_eq_zero.mp ((mul_eq_zero.mp L).resolve_left (sub_ne_zero.mpr Y))).symm
  rw [J]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp A).eq_of_lt_of_lt
    ((below _).trans_le M) ((below _).trans_le M)

#print axioms agree

end Opposite

end Torus.Projection.Box.Copies.Secant
