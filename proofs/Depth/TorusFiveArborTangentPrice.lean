import TorusFiveArborTangentAssign
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}

def occupants (f : F → F) (b : F) := univ.filter (fun x => f x = b)

theorem assignment (H : Feasible p (m+1) n z) (K : Together p m z (range (p^(m+1))))
    (X : u<p^m) (N : ¬long_pair p m z u) (b : F) :
    deals m z u (occupants (paint p m z u) b) (options m (paint p m z) u b) := by
  intro x A
  have E := (mem_filter.mp A).2
  have K' (y) (Y : y ∈ (occupants (paint p m z u) b).erase x) :
      ∃ w ∈ options m (paint p m z) u b, tag m z u x y w := by
    obtain ⟨L,V⟩ := mem_erase.mp Y
    have B := (mem_filter.mp V).2
    have Q := tag_exists H K X N L (B.trans E.symm)
    rwa [E] at Q
  choose! l L D using K'
  refine ⟨l,?_,fun y Y => ⟨L y Y,D y Y⟩⟩
  intro y Y i I J
  have T := D i I
  rw [←J] at T
  exact tag_unique H X (D y Y) T (opt.mp (L y Y)).2.1

theorem occ_count (f : F → F) : ∑ b ∈ shades f,(occupants f b).card = p := by
  have K := card_eq_sum_card_fiberwise (s:=univ) (t:=shades f)
    (fun x X => mem_image_of_mem f X)
  rw [card_univ,ZMod.card] at K
  exact K.symm

theorem price_rule (H : Feasible p (m+1) n z) (K : Together p m z (range (p^(m+1))))
    (X : u<p^m) (N : ¬long_pair p m z u) :
    p ≤ fee m (paint p m z) u + (shades (paint p m z u)).card ∧
    (4<p → (shades (paint p m z u)).card=2 → p ≤ fee m (paint p m z) u + 1) := by
  let G := paint p m z
  let S := shades (G u)
  have W := assignment H K X N
  have L (b) := (W b).bound
  have T := sum_le_sum (s:=S) (fun b _ => L b)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at T
  have Q : ∑ b ∈ S,(occupants (G u) b).card = p := occ_count _
  rw [show (∑ b ∈ S, (occupants (paint p m z u) b).card) = p from Q] at T
  refine ⟨T,fun P E => ?_⟩
  have C : S.card=2 := E
  have M : ∃ b ∈ S, 3 ≤ (occupants (G u) b).card := by
    by_contra! R
    have J := sum_le_sum (s:=S) (fun b B => Nat.le_of_lt_succ (R b B))
    rw [Q,sum_const,smul_eq_mul,C] at J
    omega
  obtain ⟨b,B,I⟩ := M
  have A := (W b).strong I (fun _ Y => (opt.mp Y).2.1)
  have R := sum_lt_sum (s:=S) (fun b _ => L b)
    ⟨b,B,lt_of_le_of_lt A (Nat.lt_succ_self _)⟩
  rw [show (∑ b ∈ S, (occupants (paint p m z u) b).card) = p from Q,
    sum_add_distrib,sum_const,smul_eq_mul,C] at R
  change p ≤ (∑ b ∈ S,(options m (paint p m z) u b).card) + 1
  omega

theorem fewer (H : Feasible p (m+1) n z) (O : 2<p) (X : u<p^m) :
    (shades (paint p m z u)).card < p := by
  obtain ⟨a,b,N,T⟩ := repeats H O X
  unfold shades
  apply lt_of_lt_of_eq _ (show (univ:Finset (ZMod p)).card = p by simp [ZMod.card])
  apply lt_of_le_of_ne card_image_le
  intro E
  have I := card_image_iff.mp E
  exact N (I (mem_univ _) (mem_univ _) T)

#print axioms price_rule
end
end Torus.Chain.Canopy.Tangent
