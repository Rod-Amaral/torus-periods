import TorusFiveArborOrbitRayEmberClique
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def improve (S:Finset (Spot q)) (p:Spot q):Prop:=
  ∀v∈rare S,∀r∈S,∀s∈S,act (turn p) (some v)≠act (turn r) (act (turn s) (some v))

theorem old_neighbors (O:outside p) (A:sees p a b) (D:b≠x)
    (E:(graph (insert p S)).edge a x):(graph S).edge a x:=
  (insert_edge.mp E).resolve_left (fun H=>D (A.uniq H O))

theorem preserve (U:∀p∈S,outside p) (L:orderly S) (B:Sparse (graph S) univ)
    (O:outside p) (P:improve S p):Sparse (graph (insert p S)) univ:=by
  apply sparse_of
  intro V Z K
  obtain ⟨a,A,b,J,D,N⟩:=lacking B Z
  have E:sees p a b:=(insert_edge.mp (K _ A _ J D)).resolve_right N
  obtain ⟨W,Y,T⟩:=others A J D Z
  have H (x) (X:x∈W):(graph S).edge a x ∧ (graph S).edge b x:=by
    obtain ⟨R,F₀,F₁⟩:=T x X
    exact ⟨old_neighbors O E F₁ (K _ A _ R F₀),old_neighbors O E.flip F₀ (K _ J _ R F₁)⟩
  have C:Clique (graph (insert p S)) W:=
    fun x X y R=>K x (T x X).1 y (T y R).1
  obtain ⟨x,X,y,R,M⟩:=old_pair O Y C
  have I:=triangle U L (H _ X).1 (H _ R).1 M
  obtain ⟨s,S₀,G₀⟩:=(H _ X).1
  obtain ⟨r,R₀,G₁⟩:=(H _ X).2
  exact P a I r R₀ s S₀ (by rw [G₀.send (U _ S₀),G₁.flip.send (U _ R₀),E.send O])

end
end Torus.Duplex.Dusk
