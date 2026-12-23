import TorusFiveArborMajorityVote
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Samples
open Torus.Compression.Pivot.Rows
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

theorem full_agree (K:Deep 3 a (a+1) D z) (i:ℕ) (I:i<3^a):
    Pair a D z i ∧ z i≡vote a D z i [ZMOD (3:ℤ)^(a+D)]:=by
  have E:z i≡z (i+3^a) [ZMOD (3:ℤ)^(a+D)]:=by
    rw [Int.modEq_iff_dvd]
    apply K i (by rw [pow_succ];omega) _ (by rw [pow_succ];omega) a le_rfl
    simp
  exact ⟨.inl E,by unfold vote;split;exact E;exact Int.ModEq.refl _⟩

theorem full_short (K:Deep 3 a (a+1) D z) (S:Short 3 a D z):
    Short 3 a D (vote a D z):=by
  intro i I j J t T P L
  exact S i I j J t T P
    ((((full_agree K j J).2.sub (full_agree K i I).2).of_dvd
      (pow_dvd_pow _ (Nat.add_le_add_right T.le D))).dvd_iff.mpr L)

theorem vote_iff :
    (∃z,Feasible 3 (a+1) (a+(d+1)+2) z ∧
      (∀i<3^a,Pair a (d+1) z i) ∧ Short 3 a (d+1) (vote a (d+1) z)) ↔
      Block 3 a (a+(d+1)):=by
  constructor
  · rintro ⟨_,H,K,S⟩
    exact vote_block H K S
  intro B
  obtain ⟨z,H,K,S⟩:=(splitting (d:=d) (by decide:0<1) (by decide:1≤2)).mpr
    ⟨B,(onePrice (by decide:2<3)).le⟩
  exact ⟨z,H,fun i I=>(full_agree K i I).1,full_short K S⟩

theorem majority729 :
    (∃z,Feasible 3 6 14 z ∧ (∀i<243,Pair 5 7 z i) ∧ Short 3 5 7 (vote 5 7 z)) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=
  (vote_iff (a:=5) (d:=6)).trans (block_iff (d:=6))

theorem vote729 (H:Feasible 3 6 14 z)
    (Q:∀i<243,Pair 5 7 z i) (S:Short 3 5 7 (vote 5 7 z)):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨w,W,_,M⟩:=majority729.mp ⟨z,H,Q,S⟩
  exact shorter729 W M

#print axioms vote_iff
#print axioms majority729
#print axioms vote729

end Samples

end Majority

end Pivot

end Torus.Compression
