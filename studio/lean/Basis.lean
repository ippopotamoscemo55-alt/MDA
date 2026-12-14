-- Predicate version of BASE_CRITERION and of the interactive finite test.
namespace MDA.Basis
variable {X : Type} (O B : (X → Prop) → Prop)

def LocalRefinement : Prop :=
  ∀ U, O U → ∀ x, U x → ∃ V, B V ∧ V x ∧ ∀ y, V y → U y

def ByUnions : Prop :=
  ∀ U, O U → ∃ D : (X → Prop) → Prop,
    (∀ V, D V → B V) ∧ ∀ x, U x ↔ ∃ V, D V ∧ V x

theorem criterion : LocalRefinement O B ↔ ByUnions O B := by
  constructor
  · intro h U ho
    refine ⟨fun V => B V ∧ ∀ y, V y → U y, fun _ hv => hv.1, ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨V,hv,hxv,sub⟩ := h U ho x hx
      exact ⟨V,⟨hv,sub⟩,hxv⟩
    · rintro ⟨V,⟨_,sub⟩,hv⟩
      exact sub x hv
  · intro h U ho x hx
    obtain ⟨D,hd,cover⟩ := h U ho
    obtain ⟨V,hv,hxv⟩ := (cover x).mp hx
    exact ⟨V,hd V hv,hxv,fun y hy => (cover y).mpr ⟨V,hv,hy⟩⟩

theorem minimal (N : X → X → Prop) (op : ∀ x, O (N x))
    (self : ∀ x, N x x) (least : ∀ x U, O U → U x → ∀ y, N x y → U y)
    (openMembers : ∀ V, B V → O V) :
    LocalRefinement O B ↔ ∀ x, B (N x) := by
  constructor
  · intro h x
    obtain ⟨V,hv,hx,sub⟩ := h (N x) (op x) x (self x)
    have eq : V = N x := funext fun y => propext ⟨sub y, least x V (openMembers V hv) hx y⟩
    exact eq ▸ hv
  · intro h U hu x hx
    exact ⟨N x,h x,self x,least x U hu hx⟩

#print axioms criterion
#print axioms minimal
end MDA.Basis
