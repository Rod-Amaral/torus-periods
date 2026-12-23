import TorusFiveArborIndex
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def shifted (n a b c x y:ℕ):Prop :=
  ∀d∈cuts n, 3*d.1≤min (a+x) (b+y)+2 → 3*d.2.1≤max (a+x) (b+y)+2 →
    3*d.2.2+x+y≤c+2 → False
instance (n a b c x y:ℕ):Decidable (shifted n a b c x y):=by unfold shifted;infer_instance

theorem indexedTest {s:Vec} {u:Vec} {l:Book} (H:Indexed l)
    (Q:u∈cuts (ruleId s l)): Tested s u.1 u.2.1 u.2.2:=by
  induction l with
  | nil=>simp [cuts,ruleId,blocksAt] at Q
  | cons e l ih=>
    rw [ruleId] at Q
    split at Q
    next B=>rw [←B];exact H e List.mem_cons_self _ Q
    exact ih (fun f W=>H f (List.mem_cons_of_mem _ W)) Q

theorem respect {R:K→ℕ} {a b c:ℕ} (H:Plays R M)
    (P:∀s t v:ℕ,3*s≤a+x+2 → 3*t≤b+y+2 → 3*v+x+y≤c+2 → payable M s t v):
    shifted (ruleId (arrangementOf R) rulebook) a b c x y:=by
  intro u Q X Y Z
  obtain ⟨A,B,C,L⟩:=indexedTest indexed Q
  have E:payable M u.1 u.2.1 u.2.2 ∨ payable M u.2.1 u.1 u.2.2:=by
    rcases le_total (a+x) (b+y) with D|D
    · exact .inl (P _ _ _ (by omega) (by omega) Z)
    exact .inr (P _ _ _ (by omega) (by omega) Z)
  obtain ⟨i,U,⟨V,W⟩|⟨V,W⟩⟩:=arrangementOf.order R _ rfl
  · have D:=L _ (H.get U A) _ (H.get V B) _ (H.get W C)
    rw [in_order] at D
    exact E.elim (fun h=>D.1 (h.shift i)) (fun h=>D.2 (h.shift i))
  have D:=L _ (H.get U A) _ (H.get V B) _ (H.get W C)
  rw [reverse_order] at D
  exact E.elim (fun h=>D.2 (h.reverse i)) (fun h=>D.1 (h.reverse i))

#print axioms respect

end Torus.Pencil.Fuse.Arbor
