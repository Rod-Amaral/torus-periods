import TorusFiveArborOrbitRayCrestAim
namespace Torus.Duplex.Ridge.Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


variable {D:ZMod q→Prop} {m:Fin t}

theorem Pair.agree (S:Pair F x y P i j) (H:Bond F T D d) (big:3≤T.card)
    (lt:d<a) (I:i∈T) (J:j∈T) (V:D v) (W:D w) (N:v≠w) (R:v∈(still F x y i)ᶜ):
    F.bit d i v=F.bit d j v:=by
  apply (switch x y _ _ S.xy).mp
  intro L
  let z:=x-F.bit d i v+F.bit d i w
  have B:=H.section big lt (i,x,v) (j,y,v) (i,z,w) I J I V V W L (by simp [Board.tag,z])
  have C:=S.full_match (.inl rfl) (.inr rfl) (S.moving (.inl rfl) (.inr rfl) S.ne R)
  have ij:=S.ne
  exact (F.ok (i,x,v) (j,y,v) (i,z,w) (by simp [ij]) (by simp [N]) (by simp [N]) B
    (Fair.twin C)).2.1 rfl

theorem Pair.follow (S:Pair F x y P i j) (I:l∈rest F y P i j)
    (H:Bond F {i,j,l} D d) (R:d<level F y P i j l)
    (V:D v) (W:D w) (N:v≠w) (L:(k,v)∈targets F x y P i j l)
    (M:m∈({i,j,l}:Finset (Fin t))) (z:ZMod 2):
    F.h (m,z,v) ≡ F.h (l,y,0) [ZMOD (2^(d+1):ℕ)]:=by
  have A:=member.mp I
  have big:3≤({i,j,l}:Finset (Fin t)).card:=by
    simp [S.ne,A.2.1.symm,A.2.2.symm]
  have lt:d<a:=Nat.lt_of_lt_of_le R maxDepth
  obtain ⟨K,U,C⟩:=target.mp L
  by_cases E:m=l
  · rw [E]
    exact S.fixed I R z v
  have B:m=i ∨ m=j:=by simpa [E] using M
  have Y:k∈({i,j,l}:Finset (Fin t)):=by simp only [mem_insert,mem_singleton];tauto
  have X:=S.agree H big lt (by simp) (by simp) V W N U
  have G:F.bit d m v=F.bit d k v:=by
    rcases B with G|G <;> rcases K with J|J <;> simp only [G,J,X]
  have P₀:=H.matching big lt (m,z,v) M V
  have Q:=H.matching big lt (k,y,v) Y V
  have C₀:=advance (H (m,z,v) M V (k,y,v) Y V) (P₀.trans (G.trans Q.symm))
  rw [←pow_succ] at C₀
  exact C₀.trans (down R C)

end
end Torus.Duplex.Ridge.Crest
