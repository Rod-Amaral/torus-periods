import TorusFiveArborLookup
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def more (n:ℕ):List Vec :=
  match n with
  | 1805 => [(0,4,4)]
  | 1108 => [(1,5,1)]
  | 1000 => [(1,6,2)]
  | 1212 => [(4,6,2)]
  | 1200 => [(4,6,5)]
  | 1211 => [(2,7,2)]
  | _ => []

set_option maxHeartbeats 3200000
theorem extraOK {s:Vec} {n:ℕ} (H:collection n≠[] → s∈collection n) :
    ∀d∈more n, Tested s d.1 d.2.1 d.2.2:=by
  intro d D
  unfold more at D
  split at D
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl
    exact new6
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl
    exact new14
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl|rfl|rfl
    · exact new21
    · exact new24
    · exact new26
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl
    exact new28
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl|rfl|rfl|rfl
    · exact new4
    · exact new33
    · exact new35
    · exact new40
  next=>
    have W:=H (by decide)
    simp only [collection,List.mem_cons,List.not_mem_nil,or_false] at W
    obtain rfl:=List.mem_singleton.mp D
    rcases W with rfl
    exact new20
  next=>contradiction

def retains (n a b c x:ℕ):Prop :=
  ∀d∈more n, 3*d.1≤min (a+x) (b+x)+2 → 3*d.2.1≤max (a+x) (b+x)+2 →
    3*d.2.2+x+x≤c+2 → False
instance (n a b c x:ℕ):Decidable (retains n a b c x):=by unfold retains;infer_instance

theorem additional {R:K→ℕ} {a b c n:ℕ} (W:collection n≠[] → arrangementOf R∈collection n) (H:Plays R M)
    (P:∀s t v:ℕ,3*s≤a+x+2 → 3*t≤b+x+2 → 3*v+x+x≤c+2 → payable M s t v):
    retains n a b c x:=by
  intro u Q X Y Z
  obtain ⟨A,B,C,L⟩:=extraOK W u Q
  have E:payable M u.1 u.2.1 u.2.2 ∨ payable M u.2.1 u.1 u.2.2:=by
    rcases le_total (a+x) (b+x) with D|D
    · exact .inl (P _ _ _ (by omega) (by omega) Z)
    exact .inr (P _ _ _ (by omega) (by omega) Z)
  obtain ⟨i,U,⟨V,W⟩|⟨V,W⟩⟩:=arrangementOf.order R _ rfl
  · have D:=L _ (H.get U A) _ (H.get V B) _ (H.get W C)
    rw [in_order] at D
    exact E.elim (fun h=>D.1 (h.shift i)) (fun h=>D.2 (h.shift i))
  have D:=L _ (H.get U A) _ (H.get V B) _ (H.get W C)
  rw [reverse_order] at D
  exact E.elim (fun h=>D.2 (h.reverse i)) (fun h=>D.1 (h.reverse i))


#print axioms additional

end Torus.Pencil.Fuse.Arbor
