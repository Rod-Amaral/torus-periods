import TorusFiveWingRotate
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def typology (R:K→ℕ):Prop :=
    (classOf R=113 ∧ layout R 3 1) ∨ (classOf R=133 ∧ layout R 1 3) ∨
    (classOf R=333 ∧ layout R 3 3) ∨ (classOf R=344 ∧ layout R 3 4) ∨
    (classOf R=446 ∧ layout R 6 4) ∨ (classOf R=566 ∧ layout R 5 6) ∨
    classOf R=777 ∨
    (classOf R≠113 ∧ classOf R≠133 ∧ classOf R≠333 ∧ classOf R≠344 ∧ classOf R≠446 ∧
     classOf R≠566 ∧ classOf R≠777)
instance (R:K→ℕ):Decidable (typology R):=by unfold typology;infer_instance

variable {R:K→ℕ}
theorem patterns (H:LegalRows R M):typology R:=by
  have P:=show ∀a b c:Fin 8,typology (triple a b c) by decide +kernel
  have D:=P ⟨_,H.small 0⟩ ⟨_,H.small 1⟩ ⟨_,H.small 2⟩
  change typology (row (encode R)) at D
  rwa [decode] at D

theorem raw_bound (H:within M x y) (P:0<points (M i u)):x≤9 ∧ y≤9:=by
  have:=H i u P
  omega

theorem price_at (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (h u:K)
    (Q:0<unitsFor (design (trim z) p h u)):
    let N:=populations (design (trim z) p)
    beam N h u 1≤9 ∧ beam N h u 2≤9:=by
  have G:=within_for H E h u
  have F:=by_branch H E h u
  obtain ⟨i,P⟩:∃i:K,0<hits (trim z) h i (augment p 2 u) 3:=by
    by_contra! L
    have B:strip (trim z) h p 2 u=0:=sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i))
    omega
  have T:=census (trim z) h i (augment p 2 u) 1
  obtain ⟨v,V⟩:∃v:K,0<points (lines (trim z) h (augment p 2 u) 1 i v):=by
    by_contra! L
    simp only [lines,future_size] at L
    rw [sum_eq_zero (fun v _=>Nat.eq_zero_of_le_zero (L v))] at T
    exact P.ne T
  exact raw_bound G V

#print axioms price_at

end Torus.Pencil.Fuse.Wing
