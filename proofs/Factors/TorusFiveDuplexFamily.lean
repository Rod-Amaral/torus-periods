import TorusFiveDuplexCell
namespace Torus.Duplex
open Digits Mix
variable {U V:Type} {a b:ℕ}

abbrev Bin (U V:Type) (a:ℕ) := ((U × Fin 2) ⊕ V) ↪ Fin (2^a)
abbrev Tri (U V:Type) (b:ℕ) := (U ⊕ (V × Fin 2)) ↪ Fin (3^b)

def left (l:U ⊕ V) (u:Fin 3) : (U × Fin 2) ⊕ V :=
  l.elim (fun v => .inl (v,bit u)) Sum.inr
def right (l:U ⊕ V) (x:Fin 2) : U ⊕ (V × Fin 2) :=
  l.elim Sum.inl (fun v => .inr (v,x))
def last (l:U ⊕ V) (i:Cell) : ℕ :=
  l.elim (fun _ => digit i) (fun _ => (bit i.2).val)

def one (w:Bin U V a) (l:U ⊕ V) (i:Cell) : Point :=
  pack 2 a i.1 (w (left l i.2)) 0
def two (e:Tri U V b) (l:U ⊕ V) (i:Cell) : Point :=
  pack 3 b i.2 (e (right l i.1)) (last l i)
variable {w:Bin U V a} {e:Tri U V b} {i j k:Cell} {l h:U ⊕ V}

theorem unique_label (ij:i≠j)
    (L:Flat 2 (2^a:ℕ) (one w l i) (one w l j) (one w h k))
    (M:Flat 3 (3^(b+1):ℕ) (two e l i) (two e l j) (two e h k)) : l=h := by
  have work : (i.1≠j.1 ∧ left l i.2=left l j.2) ∨ (i.2≠j.2 ∧ right l i.1=right l j.1) := by
    cases l with
    | inl u =>
      by_cases g : i.2=j.2
      · exact Or.inl ⟨fun d => ij (Prod.ext d g),by rw [g]⟩
      exact Or.inr ⟨g,rfl⟩
    | inr v =>
      by_cases g : i.1=j.1
      · exact Or.inr ⟨fun d => ij (Prod.ext g d),by rw [g]⟩
      exact Or.inl ⟨g,rfl⟩
  rcases work with ⟨n,d⟩|⟨n,d⟩
  · unfold one at L
    rw [←d] at L
    have H := w.injective (code Nat.prime_two le_rfl L n)
    cases l <;> cases h <;> simp [left] at H ⊢ <;> tauto
  unfold two at M
  rw [←d] at M
  have H := e.injective (code Nat.prime_three (Nat.le_succ _) M n)
  cases l <;> cases h <;> simp [right] at H ⊢ <;> tauto

theorem avoid_label (i j k:(U ⊕ V) × Cell)
    (L:Flat 2 (2^a:ℕ) (one w i.1 i.2) (one w j.1 j.2) (one w k.1 k.2))
    (M:Flat 3 (3^(b+1):ℕ) (two e i.1 i.2) (two e j.1 j.2) (two e k.1 k.2))
    (ij:i≠j) (ik:i≠k) (jk:j≠k) : i.1≠j.1 := by
  rcases i with ⟨l,i⟩
  rcases j with ⟨g,j⟩
  rcases k with ⟨h,k⟩
  change l≠g
  rintro rfl
  have ne : i≠j := fun d => ij (Prod.ext rfl d)
  have same : l=h := unique_label ne L M
  subst h
  have x : i≠k := fun d => ik (Prod.ext rfl d)
  have y : j≠k := fun d => jk (Prod.ext rfl d)
  cases l with
  | inl u =>
    let f : Fin 2 ↪ Fin (2^a) :=
      ⟨fun d => w (.inl (u,d)),fun _ _ h => (Prod.mk.inj (Sum.inl.inj (w.injective h))).2⟩
    exact pair (w:=f) (e:=e (.inl u)) L M ne x y
  | inr v =>
    let f : Fin 2 ↪ Fin (3^b) :=
      ⟨fun d => e (.inr (v,d)),fun _ _ h => (Prod.mk.inj (Sum.inr.inj (e.injective h))).2⟩
    exact other (e:=f) M ne x y

#print axioms avoid_label
end Torus.Duplex
