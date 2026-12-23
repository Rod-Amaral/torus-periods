import TorusFiveFairExact
import TorusFiveDuoPrefix
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Tall Extension
abbrev Ix (q t:ℕ) := Fin t × ZMod 2 × ZMod q

def loc (x:ZMod p) (h:ℤ) : Point := (x.val,h)

structure Board (q a b t:ℕ) where
  h : Ix q t → ℤ
  ok : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    Line 2 (2^a) (loc i.2.1 (h i)) (loc j.2.1 (h j)) (loc k.2.1 (h k)) →
    Line q (q^(b+1)) (loc i.2.2 (h i)) (loc j.2.2 (h j)) (loc k.2.2 (h k)) →
    i.1 ≠ j.1 ∧ i.1 ≠ k.1 ∧ j.1 ≠ k.1

theorem vertical (x:ZMod p) (i j k:ℤ) :
    Line p n (loc x i) (loc x j) (loc x k) :=
  ⟨j-i,k-i,0,1,by simp [loc],by simp [loc],by simp [loc],by simp [loc]⟩

variable [Fact q.Prime]

theorem unif {f:Fin t × Fin (2*q) → Point} (ht:3≤t) (hf:Separate (2*q) n f) :
    Function.Injective (fun i => (i.1, ((f i).1:ZMod (2*q)))) := by
  intro i j e
  apply uniform ht hf (fun i => ((f i).1:ZMod (2*q))) _ (Prod.mk.inj e).2 (Prod.mk.inj e).1
  intro d i hi j hj k hk
  have eq (z) (hz:z ∈ part univ (fun i => ((f i).1:ZMod (2*q))) d) :
      (loc d (f z).2).1 ≡ (f z).1 [ZMOD ((2*q):ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [loc] using (mem_part.mp hz).2.symm
  exact line_congr (eq i hi) (Int.ModEq.refl _) (eq j hj) (Int.ModEq.refl _)
    (eq k hk) (Int.ModEq.refl _) (vertical d _ _ _)

theorem from_labels (hcq:Nat.Coprime 2 q) (ht:3≤t) (h:Labels (2*q) (2^a*q^(b+1)) t) :
    Nonempty (Board q a b t) := by
  obtain ⟨f,hf⟩ := h
  let c := ZMod.chineseRemainder hcq
  let g (i:Fin t × Fin (2*q)) : Ix q t := (i.1,c ((f i).1:ZMod (2*q)))
  have bi : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j e => unif ht hf (Prod.ext (Prod.mk.inj e).1
      (c.injective (Prod.mk.inj e).2)),by simp [Ix]⟩
  let e := (Equiv.ofBijective g bi).symm
  have eq (i:Ix q t) : g (e i) = i := (Equiv.ofBijective g bi).apply_symm_apply i
  have col (i:Ix q t) : (((f (e i)).1:ZMod 2),((f (e i)).1:ZMod q)) = i.2 := by
    have H := (Prod.mk.inj (eq i)).2
    change c ((f (e i)).1:ZMod (2*q)) = i.2 at H
    rw [map_intCast] at H
    exact H
  let y (i:Ix q t) := (f (e i)).2
  have bin (i:Ix q t) : (loc i.2.1 (y i)).1 ≡ (f (e i)).1 [ZMOD (2:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff];simpa [loc] using (Prod.mk.inj (col i)).1.symm
  have tri (i:Ix q t) : (loc i.2.2 (y i)).1 ≡ (f (e i)).1 [ZMOD (q:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff];simpa [loc] using (Prod.mk.inj (col i)).2.symm
  have hc : Nat.Coprime (2*2^a) (q*q^(b+1)) := by
    rw [←pow_succ',←pow_succ']
    exact (hcq.pow_left _).pow_right _
  refine ⟨⟨y,?_⟩⟩
  intro i j k ij ik jk L M
  have H := hf _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    ((split hc _ _ _).mpr ⟨line_congr (bin i) (Int.ModEq.refl _) (bin j) (Int.ModEq.refl _)
      (bin k) (Int.ModEq.refl _) L, line_congr (tri i) (Int.ModEq.refl _) (tri j)
      (Int.ModEq.refl _) (tri k) (Int.ModEq.refl _) M⟩)
  have fst (l:Ix q t) : (e l).1=l.1 := (Prod.mk.inj (eq l)).1
  rwa [fst,fst,fst] at H

#print axioms from_labels
end Torus.Duplex.Ridge
