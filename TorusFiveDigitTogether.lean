import TorusFiveDigitBack
import TorusFiveDigitScale

/-! A two-colouring of the private points respects both directions of incidence. -/
namespace Torus.BinaryCases.Geo
open Rigid Finset
variable {p : ℕ}

def Between (A B : Finset (XY p)) (f g : XY p → Bool) : Prop :=
  ∀ x ∈ A, x ∉ B → ∀ y ∈ A, y ∉ B → x ≠ y →
    ∀ z ∈ B, z ∉ A → det x y z = 0 → f x = f y → g z = f x

def Together (A B : Finset (XY p)) :=
  ∀ f g, Between A B f g → Between B A g f →
    ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → f x = g y

variable {A B : Finset (XY p)} {O : XY p} {E : ZMod p → V p}
  {U W : Root p} {L M : Chord p} [Fact p.Prime]

theorem Display.together (v : Display A B O E) (oa : O ∈ A) (ob : O ∈ B)
    (test : Recognize E U) (rev : Reverse E W) (sep : Separates E)
    (fw : Hits E L) (bw : BackHits E M) (fixed : Fixed (build U W L M)) : Together A B := by
  obtain ⟨F,a,⟨X⟩,⟨Y⟩⟩ := v
  have hx := root_iff a X Y test
  have hy := back_iff a X Y rev
  have inj : Function.Injective Y.pt := by
    intro i j e
    have r := Y.rep i
    rw [e] at r
    exact sep i j (r.flip.chain (Y.rep j))
  intro f g left right
  let c : Color p := fun s i => if s then g (Y.pt i) else f (X.pt i)
  have good : Respects (build U W L M) c := by
    intro s x y z link
    cases s
    · obtain ⟨ne,u,v,w,e⟩ := of_decide_eq_true (show
        decide (x ≠ y ∧ U x ≠ 0 ∧ U y ≠ 0 ∧ W z ≠ 0 ∧ L x y z = 0) = true from link)
      exact left _ (X.mem x) (mt (hx x).mpr u) _ (X.mem y) (mt (hx y).mpr v)
        (X.inj.ne ne) _ (Y.mem z) (mt (hy z).mpr w)
        (a.line (X.rep x) (X.rep y) (Y.rep z) (fw x y z e))
    obtain ⟨ne,u,v,w,e⟩ := of_decide_eq_true (show
      decide (x ≠ y ∧ W x ≠ 0 ∧ W y ≠ 0 ∧ U z ≠ 0 ∧ M x y z = 0) = true from link)
    exact right _ (Y.mem x) (mt (hy x).mpr u) _ (Y.mem y) (mt (hy y).mpr v)
      (inj.ne ne) _ (X.mem z) (mt (hx z).mpr w)
      (a.line (Y.rep x) (Y.rep y) (X.rep z) (bw x y z e))
  intro x xa xb y yb ya
  obtain ⟨i,rfl⟩ := X.cover x xa (fun e => xb (e.symm ▸ ob))
  obtain ⟨j,rfl⟩ := Y.cover y yb (fun e => ya (e.symm ▸ oa))
  exact fixed c good false i (decide_eq_true (mt (hx i).mp xb)) true j
    (decide_eq_true (mt (hy j).mp ya))

theorem same_oval (v : Display A B O (para 1 0 0)) (oa : O ∈ A) (ob : O ∈ B) :
    A = B := by
  obtain ⟨F,a,⟨X⟩,⟨Y⟩⟩ := v
  ext x
  by_cases xo : x = O
  · simp [xo,oa,ob]
  constructor
  · intro hx
    obtain ⟨u,rfl⟩ := X.cover x hx xo
    exact (root_iff a X Y par_roots u).mp (by simp [rp,quad])
  intro hy
  obtain ⟨u,rfl⟩ := Y.cover x hy xo
  exact (back_iff a X Y rev_para_roots u).mp (by simp [rp,quad])

theorem two_common (pSide : Complete p false) (hSide : Complete p true)
    (ho : 2 < p) (ha : Arc A) (ca : A.card = p+1) (hb : Arc B) (cb : B.card = p+1)
    (diff : A ≠ B) (shared : 2 ≤ (A ∩ B).card) : Together A B := by
  obtain ⟨O,hO,Z,hZ,oz⟩ := one_lt_card.mp shared
  obtain ⟨oa,ob⟩ := mem_inter.mp hO
  obtain ⟨za,zb⟩ := mem_inter.mp hZ
  rcases normalize (Fact.out : p.Prime) ho ha ca oa hb cb ob with ⟨a,b,d,nz,v⟩|⟨a,b,d,nz,v⟩
  · obtain ⟨F,h,⟨X⟩,⟨Y⟩⟩ := v
    obtain ⟨t,et⟩ := X.cover _ za oz.symm
    have root := (root_iff h X Y par_roots t).mpr (et.symm ▸ zb)
    have m := Display.para_root (A:=A) (B:=B) (O:=O) ⟨F,h,⟨X⟩,⟨Y⟩⟩ root
    have ne : ¬ (a=1 ∧ 2*a*t+b-2*t=0) := by
      rintro ⟨e,g⟩
      rw [g,e] at m
      exact diff (same_oval m oa ob)
    exact m.together oa ob par_roots rev_para_roots sep_para par_hits rev_hits
      (same_fixed pSide nz ne)
  obtain ⟨F,h,⟨X⟩,⟨Y⟩⟩ := v
  obtain ⟨t,et⟩ := X.cover _ za oz.symm
  have root := (root_iff h X Y (hyp_roots nz) t).mpr (et.symm ▸ zb)
  obtain ⟨a',d',nd,m⟩ := Display.hyper_root (A:=A) (B:=B) (O:=O) ⟨F,h,⟨X⟩,⟨Y⟩⟩ nz root
  exact m.together oa ob (hyp_roots nd) rev_hyp_roots sep_hyper hyp_hits rev_hyper
    (diff_fixed hSide nd)

#print axioms two_common
end Torus.BinaryCases.Geo
