import TorusFiveArborRepairPopular
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

def pick (a e:ℕ) (z:ℕ→ℤ) (i:Fin (3^a)):Fin (3^1):=
  if z (i.val+3^a)≡z (i.val+3^a*2) [ZMOD (3:ℤ)^(a+e)] then 1 else 0

theorem ballot (i:Fin (3^a)):vote a e z i.val=z (index i (pick a e z i)):=by
  unfold pick vote
  split
  · simp [index]
  simp [index]

noncomputable def system (a e:ℕ) (z:ℕ→ℤ):Finset (Event (Fin (3^a)) 3):=
  hazards 1 1 3 a (e+1) (row z (pick a e z))

theorem ballot_system (ha:0<a) (H:Feasible 3 (a+1) n z)
    (Q:∀i<3^a,Pair a e z i) (A:Apart 3 a (e+1) (vote a e z)):
    ∀S∈system a e z,Equation S:=by
  apply equations ha H ballot _ A
  intro i I j J _
  exact lt_of_lt_of_le (by decide:3^1<2+2)
    (Nat.add_le_add (vote_support (Q _ I)) (vote_support (Q _ J)))

theorem ballot_block (L:Lip 3 z)
    (G:¬∃F⊆system a e z,Core F):Block 3 a (a+(e+1+1)):=by
  have K:¬Covers (system a e z):=mt (core_iff (fun _ T=>affineHazards T)).mp G
  obtain ⟨_,V⟩:=Classical.byContradiction K
  exact block L V

theorem obstruction (ha:0<a) (H:Feasible 3 (a+1) n z)
    (Q:∀i<3^a,Pair a e z i) (A:Apart 3 a (e+1) (vote a e z))
    (N:¬Block 3 a (a+(e+1+1))):
    ∃F⊆system a e z,Core F ∧ ∀S∈F,Equation S:=by
  have K:∃F⊆system a e z,Core F:=Classical.byContradiction
    (fun D=>N (ballot_block H.lip D))
  obtain ⟨F,V,W⟩:=K
  exact ⟨F,V,W,fun _ T=>ballot_system ha H Q A _ (V T)⟩

set_option maxRecDepth 8192

theorem ten729 (H:Feasible 3 6 14 z)
    (Q:∀i<243,Pair 5 5 z i) (A:Apart 3 5 6 (vote 5 5 z)):
    (exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k)
    ∨ ∃F⊆system 5 5 z,Core F ∧ ∀S∈F,Equation S:=by
  by_cases K:Block 3 5 12
  · obtain ⟨v,V,_,M⟩:=(block_iff (d:=6)).mp K
    exact .inl (shorter729 V M)
  exact .inr (obstruction (a:=5) (e:=5) (by decide) H Q A K)

theorem sparse729 (L:Lip 3 z) (P:Peels (system 5 5 z)):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,K⟩:=solve (fun _ T=>affineHazards T) P
  obtain ⟨v,V,_,M⟩:=(block_iff (a:=5) (d:=6)).mp (block L K)
  exact shorter729 V M

#print axioms ballot_system
#print axioms ten729
#print axioms sparse729

end Column

end Repair

end Torus.Compression
